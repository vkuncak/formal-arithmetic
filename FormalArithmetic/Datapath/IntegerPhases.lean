import FormalArithmetic.Datapath.DivisionNormalize
import FormalArithmetic.Datapath.IntegerDivision

/-!
# One- and two-decision clocks in the integer divider

Suppose the integer divider needs five more radix-8 digits after setup.
It could produce two, two and one in successive clocks. The design in
§19.3 chooses two, one and two. Saving a pair for the final clock lets the
circuit form the incremented quotient from the last two decisions. The
difference between the operands' leading exponents determines the digit
budget. An odd budget of at least three puts the short clock just before
the final pair. A budget of one takes a single short clock.

The short clock changes what the next clock can read. Its direct 10-bit
estimate selects one digit. A paired clock also uses an 11-bit look-ahead
path to select the next digit. Each path must save the residual rows and
enough digit history for its successor. Alongside the 71-bit rows, two
65-bit registers hold a quotient prefix and its predecessor. When the
operands have opposite signs, these registers append negated digits.
The invariant reconstructs the scaled dividend at every active clock,
including the boundary between the short clock and the final pair.
-/

namespace FormalArithmetic.Datapath.IntegerDivision
open FormalArithmetic.Datapath.Radix8 FormalArithmetic.SRT

/-- **Source:** Russinoff §§19.3–19.4, Lemmas 19.15–19.19.
**Definition:** The integer SRT clock registers, including the two 65-bit signed quotient candidates.
**Rationale:** Each selected digit updates the redundant residual and the running quotient with its predecessor.
**Formalization:** The inherited feedback register also retains the previous row pair for prediction. -/
structure PhaseRegs where
  rows : FeedbackRegisters
  quot : BitVec 65
  minus : BitVec 65
deriving DecidableEq, Repr

private def signedDigit (neg : Bool) (k : Int) := if neg then -k else k

private def firstEstimate (r : FeedbackRegisters) := (directEstimate r.pos r.neg).toInt

private def secondEstimate (r : FeedbackRegisters) (div : BitVec 71) (k : Int) :=
  (predictedEstimate r.olderPos r.olderNeg div r.olderDigit.toInt k).toInt

private def phaseLoad (neg : Bool) (bin : Fin 64) (input div : BitVec 71) : PhaseRegs :=
  let k := signedDigit neg (div8Digit bin (directEstimate input 0).toInt)
  ⟨loadRows bin input div, BitVec.ofInt 65 k,BitVec.ofInt 65 (k-1)⟩

/-- **Source:** Russinoff §19.3, phase-dependent quotient and residual update.
**Definition:** Advance the direct-estimate stage and conditionally the predictor stage, appending each emitted signed digit to the 65-bit quotient words.
**Rationale:** A short clock bypasses the second decision and still retains enough history to use the look-ahead estimate next time.
**Formalization:** The clock kind is a Boolean enable for the second datapath. -/
def phaseStep (neg pair : Bool) (bin : Fin 64) (div : BitVec 71) (s : PhaseRegs) : PhaseRegs :=
  let k := div8Digit bin (firstEstimate s.rows)
  let mid := wordDigit s.quot s.minus (signedDigit neg k)
  if pair then
    let j := div8Digit bin (secondEstimate s.rows div k)
    let fin := wordDigit mid.1 mid.2 (signedDigit neg j)
    ⟨advance div bin s.rows,fin.1,fin.2⟩
  else ⟨advanceOne div bin s.rows,mid.1,mid.2⟩

private def isPair (m c : Nat) := decide (completedDigits m (c+1) = completedDigits m c + 2)

/-- **Source:** Russinoff §19.3, Eq. (19.8), the three schedules.
**Definition:** Load the setup digit, then apply one direct or two direct/predicted decisions on each requested active clock.
**Rationale:** The penultimate short clock must preserve a different generation of predictor history.
**Formalization:** The observable execution domain is the setup clock through the terminal index $(m+1)/2$. -/
def phaseAt (neg : Bool) (bin : Fin 64) (input div : BitVec 71) (m : Nat) : Nat → PhaseRegs
  | 0 => phaseLoad neg bin input div
  | c+1 => phaseStep neg (isPair m c) bin div (phaseAt neg bin input div m c)

/-- **Source:** Russinoff §§19.3–19.4, Lemmas 19.14–19.18.
**Definition:** The state represents an exact scaled dividend, a bounded residual, and the corresponding signed fixed-width quotient prefix and predecessor.
**Rationale:** Carry-save row wraps and legal signed digits coexist with an unbounded mathematical witness used only in the proof.
**Formalization:** The schedule index counts completed decisions after setup. -/
def PhaseInvariant (neg : Bool) (x d : Rat) (div : BitVec 71) (j : Nat) (s : PhaseRegs) : Prop :=
  ∃ (q : Int) (math : State), Represents div d s.rows math ∧
    (8 : Rat)^j*x=(q : Rat)*d+math.remainder ∧
    s.quot=BitVec.ofInt 65 (signedDigit neg q) ∧ s.minus=BitVec.ofInt 65 (signedDigit neg q-1)

private theorem append_signed (neg : Bool) (q k : Int) (lo : -4≤k) (hi : k≤4) :
    wordDigit (BitVec.ofInt 65 (signedDigit neg q)) (BitVec.ofInt 65 (signedDigit neg q-1))
      (signedDigit neg k) =
      (BitVec.ofInt 65 (signedDigit neg (8*q+k)),BitVec.ofInt 65 (signedDigit neg (8*q+k)-1)) := by
  cases neg <;> simp only [signedDigit,Bool.false_eq_true,ite_false,ite_true]
  · exact wordDigit_eq _ _ lo hi
  · rw [wordDigit_eq (-q) (-k) (by omega) (by omega)]
    have e : 8*(-q)+ -k= -(8*q+k) := by omega
    rw [e]

private theorem phaseStep_correct (neg pair : Bool) (x d : Rat) (dl : 1/2≤d) (dh : d<1)
    (div : BitVec 71) (divRep : d=(div.toNat : Rat)/2^67) (j : Nat) (s : PhaseRegs)
    (inv : PhaseInvariant neg x d div j s) :
    PhaseInvariant neg x d div (j+(if pair then 2 else 1)) (phaseStep neg pair (div8Bin d) div s) := by
  obtain ⟨q,math,rep,identity,qp,qm⟩ := inv
  let a := firstEstimate s.rows
  let k := div8Digit (div8Bin d) a
  let b := secondEstimate s.rows div k
  let l := div8Digit (div8Bin d) b
  have kbound : -4≤k ∧ k≤4 := legalDigit _ _
  have lbound : -4≤l ∧ l≤4 := legalDigit _ _
  cases pair
  · refine ⟨8*q+k,digit d math a,advanceOne_represents div d dl dh divRep _ _ rep,?_,?_⟩
    · change 8^(j+1)*x = ((8*q+k : Int) : Rat)*d+(8*math.remainder-(k : Rat)*d)
      simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat,Rat.pow_succ]; grind
    · simp only [phaseStep,Bool.false_eq_true,ite_false,qp,qm]
      rw [append_signed neg q k kbound.1 kbound.2]; exact ⟨rfl,rfl⟩
  · refine ⟨8*(8*q+k)+l,feedbackCycle d math s.rows.pos s.rows.neg s.rows.olderPos s.rows.olderNeg div s.rows.olderDigit.toInt,
      advance_represents div d dl dh divRep _ _ rep,?_,?_⟩
    · change 8^(j+2)*x = ((8*(8*q+k)+l : Int) : Rat)*d+(8*(8*math.remainder-(k : Rat)*d)-(l : Rat)*d)
      simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat,Rat.pow_succ]; grind
    · simp only [phaseStep,ite_true,qp,qm]
      rw [append_signed neg q k kbound.1 kbound.2,append_signed neg (8*q+k) l lbound.1 lbound.2]
      exact ⟨rfl,rfl⟩

/-- **Source:** Russinoff §19.3, Lemmas 18.6 and 19.15.
**Statement:** The actual phase-selected 65-bit quotient words and bounded 71-bit residual reconstruct the scaled dividend at every active clock, including the short cycle and its successor.
**Proof:** Initialize from the verified normalized setup, then induct on clocks, using the one- or two-decision transition as required by the cumulative digit schedule.
**Formalization:** All predictor-history premises are internal, and the only input conditions concern normalized port encodings. -/
theorem phaseAt_correct (neg : Bool) (x d : Rat) (dl : 1/2≤d) (dh : d<1) (xl : 0<x) (xh : x<2*d)
    (input div : BitVec 71) (divRep : d=(div.toNat : Rat)/2^67) (inputRep : x/8=(input.toNat : Rat)/2^67)
    (m c : Nat) (active : c≤(m+1)/2) :
    PhaseInvariant neg x d div (completedDigits m c) (phaseAt neg (div8Bin d) input div m c) := by
  induction c with
  | zero =>
    have count : completedDigits m 0=0 := by
      simp only [completedDigits]; split
      · omega
      · split <;> rfl
    have rep := registersAt_represents x d input div dl dh xl xh divRep inputRep 0
    let k := div8Digit (div8Bin d) (directEstimate input 0).toInt
    rw [count]
    refine ⟨k,arithmeticAt x d input div 0,rep,?_,rfl,rfl⟩
    change 8^0*x=(k : Rat)*d+(8*(x/8)-(k : Rat)*d)
    grind
  | succ c ih =>
    have act : c<(m+1)/2 := by omega
    have bounds := completedDigits_step m c act
    have cnt : completedDigits m (c+1)=completedDigits m c+(if isPair m c then 2 else 1) := by
      simp only [isPair,decide_eq_true_eq]; split <;> omega
    rw [cnt]; exact phaseStep_correct neg _ x d dl dh div divRep _ _ (ih (by omega))

end FormalArithmetic.Datapath.IntegerDivision
