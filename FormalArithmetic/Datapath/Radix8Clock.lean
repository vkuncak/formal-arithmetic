import FormalArithmetic.Datapath.Radix8Feedback

/-!
# Running the paired radix-8 residual kernel

A snapshot of the current remainder suffices to describe long division
on paper. Predicting the second digit in hardware also requires a record
of how the divider arrived there. Four 71-bit words cross each clock edge.
Two describe the current residual. The other two, together with a
four-bit signed digit, record the most recent update. The direct high-slice
estimate reads the current pair. The look-ahead estimate starts from the
saved pair and the history digit. The table selects two quotient digits;
two carry-save updates produce the intermediate and final rows. Both
pairs have a use at the next clock edge.

The operand ports contain fixed-point encodings of the normalized inputs.
The input row holds $2^{67}x/8$, while the divisor port holds $2^{67}d$.
Setup starts with a zero negative row and selects one digit. Thereafter
the bound on the residual, its signed fixed-point representation, and the
predictor history all follow by induction over completed paired clocks.

The observer `arithmeticAt` accumulates the digits actually selected on
the word feedback path. After $c$ clocks its quotient and residual reconstruct
the dividend as $x=dQ+64^{-c}R$. Because $|R| \leq 4d/7$, the normalized
quotient differs from $Q$ by at most $(4/7)64^{-c}$. This also explains why
one can compare two implementations by error and final rounding even when
a table boundary allows them to choose different intermediate digits.
-/
namespace FormalArithmetic.Datapath.Radix8
open FormalArithmetic.SRT

private theorem count_le (t : Nat → Int) (e : Int) (j : Nat) : selectIndex t e j ≤ j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => simp only [selectIndex]; split <;> omega

private theorem selected_fits (bin : Fin 64) (e : Int) :
    (BitVec.ofInt 4 (div8Digit bin e)).toInt = div8Digit bin e := by
  have h := count_le (div8Threshold bin) e 8
  unfold div8Digit
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

private def drivenRows (p n div : BitVec 71) (k : Int) :=
  updateRows p n (BitVec.ofInt 71 (-(k*(div.toNat : Int))))

private theorem rows_wrap (p n div : BitVec 71) (k r w : Int)
    (rep : r = (p.toNat : Int)-n.toNat+2^71*w) :
    let t := drivenRows p n div k
    ∃ turn : Int, 8*r-k*div.toNat = (t.1.toNat : Int)-t.2.toNat+2^71*turn := by
  let t := drivenRows p n div k
  let z : Int := 8*r-k*div.toNat
  let dif : Int := (t.1.toNat : Int)-t.2.toNat
  let multiple := BitVec.ofInt 71 (-(k*(div.toNat : Int)))
  have eqn := updateRows_correct p n multiple
  change t.1-t.2 = 8*(p-n)+multiple at eqn
  have raw := congrArg BitVec.toNat eqn
  have oldP := p.isLt
  have oldN := n.isLt
  have tn := t.2.isLt
  have tp := t.1.isLt
  have mult : (multiple.toNat : Int) = (-(k*(div.toNat : Int)))%2^71 := by
    simp only [multiple, BitVec.toNat_ofInt]; omega
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul,
    show (8 : BitVec 71).toNat=8 by rfl] at raw
  change ∃ turn, z=dif+2^71*turn
  refine ⟨(z-dif)/2^71, ?_⟩
  dsimp [z,dif]
  omega

/-- **Source:** Russinoff §18.3, residual feedback and digit history.
**Definition:** The state at a paired-clock edge contains two generations of redundant rows and the four-bit most recent signed digit.
**Rationale:** The next clock can select digits from both the direct and look-ahead paths.
**Formalization:** A word-facing residual kernel stores only bounded-width fields. -/
structure FeedbackRegisters where
  pos : BitVec 71
  neg : BitVec 71
  olderPos : BitVec 71
  olderNeg : BitVec 71
  olderDigit : BitVec 4
deriving DecidableEq, Repr

private def chosen (bin : Fin 64) (div : BitVec 71) (s : FeedbackRegisters) : Int × Int :=
  let k := div8Digit bin (directEstimate s.pos s.neg).toInt
  (k, div8Digit bin (predictedEstimate s.olderPos s.olderNeg div s.olderDigit.toInt k).toInt)

/-- **Source:** Russinoff §§18.1–18.3, double-iteration feedback.
**Definition:** Compute both quotient digits and remainder updates. Retain the first intermediate pair for the next prediction and the second pair for the direct input.
**Rationale:** Saving the appropriate history lets prediction overlap full-row feedback.
**Formalization:** The divisor and bin are stable operand ports in this normalized kernel. -/
def advance (div : BitVec 71) (bin : Fin 64) (s : FeedbackRegisters) : FeedbackRegisters :=
  let ks := chosen bin div s
  let mid := drivenRows s.pos s.neg div ks.1
  let fin := drivenRows mid.1 mid.2 div ks.2
  ⟨fin.1,fin.2,mid.1,mid.2,BitVec.ofInt 4 ks.2⟩

/-- **Source:** Russinoff §18.3, Lemma 18.6.
**Definition:** A clock-edge arithmetic state is represented by the present rows and agrees modulo the predictor width with the saved previous update.
**Rationale:** Both pieces of information are needed to justify every estimated digit in a further paired clock.
**Formalization:** A single integer residual witness has 67 fractional bits; wrap counts are proof data. -/
def Represents (div : BitVec 71) (d : Rat) (regs : FeedbackRegisters) (s : State) : Prop :=
  -(4/7*d) ≤ s.remainder ∧ s.remainder ≤ 4/7*d ∧
  ∃ r now hist : Int, s.remainder = (r : Rat)/2^67 ∧
    r = (regs.pos.toNat : Int)-regs.neg.toNat+2^71*now ∧
    r = 8*((regs.olderPos.toNat : Int)-regs.olderNeg.toNat)-regs.olderDigit.toInt*div.toNat+2^68*hist

/-- **Source:** Russinoff §18.3, induction in Lemma 18.6.
**Statement:** Every paired-clock transition re-establishes the input representation for the next clock, including the saved predictor history and residual bound.
**Proof:** Apply the two-estimate theorem and the modular compressor identity twice. Save the first residual in the history. Four bits suffice for every selected digit.
**Formalization:** The arithmetic next state uses exactly the estimates computed by the word transition. -/
theorem advance_represents (div : BitVec 71) (d : Rat) (dl : 1/2 ≤ d) (dh : d < 1)
    (divRep : d=(div.toNat : Rat)/2^67) (regs : FeedbackRegisters) (s : State)
    (h : Represents div d regs s) :
    Represents div d (advance div (div8Bin d) regs)
      (feedbackCycle d s regs.pos regs.neg regs.olderPos regs.olderNeg div regs.olderDigit.toInt) := by
  obtain ⟨lo,hi,r,now,hist,decode,cur,old⟩ := h
  let ks := chosen (div8Bin d) div regs
  let mid := drivenRows regs.pos regs.neg div ks.1
  let r' := 8*r-ks.1*div.toNat
  let r'' := 8*r'-ks.2*div.toNat
  obtain ⟨wm, eqm⟩ := rows_wrap regs.pos regs.neg div ks.1 r now cur
  change r' = (mid.1.toNat : Int)-mid.2.toNat+2^71*wm at eqm
  obtain ⟨wf, eqf⟩ := rows_wrap mid.1 mid.2 div ks.2 r' wm eqm
  have bound := feedbackCycle_bound d s regs.pos regs.neg regs.olderPos regs.olderNeg div
    regs.olderDigit.toInt r now hist dl dh divRep decode ⟨lo,hi⟩ cur old
  refine ⟨bound.1,bound.2,r'',wf,64*wm,?_,eqf,?_⟩
  · change 8*(8*s.remainder-(ks.1 : Rat)*d)-(ks.2 : Rat)*d = (r'' : Rat)/2^67
    dsimp [r'',r']
    simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_ofNat, Rat.intCast_natCast]
    grind
  · change r'' = 8*((mid.1.toNat : Int)-mid.2.toNat)-(BitVec.ofInt 4 ks.2).toInt*div.toNat+_
    have fits : (BitVec.ofInt 4 ks.2).toInt=ks.2 := selected_fits _ _
    rw [fits]
    dsimp [r'']
    grind

/-- **Source:** Russinoff §19.3, single-decision iterative clock.
**Definition:** Advance the direct estimate and its redundant residual once, retaining the old rows and the emitted digit for the next predictor.
**Rationale:** Omitting the second decision changes the phase of the following two-digit clock.
**Formalization:** Uses the same compressor, direct estimator and four-bit digit encoding as the paired transition. -/
def advanceOne (div : BitVec 71) (bin : Fin 64) (s : FeedbackRegisters) : FeedbackRegisters :=
  let k := div8Digit bin (directEstimate s.pos s.neg).toInt
  let mid := drivenRows s.pos s.neg div k
  ⟨mid.1,mid.2,s.pos,s.neg,BitVec.ofInt 4 k⟩

/-- **Source:** Russinoff §19.3 and Lemma 18.6, direct-estimate phase.
**Statement:** A one-decision clock re-establishes both the residual bound and the saved-row history needed by the next look-ahead decision.
**Proof:** Apply the fixed-slice estimate and table theorem; the carry-save identity and the incoming row wrap give the new representation.
**Formalization:** The short cycle can therefore be followed by either a one- or a two-decision clock without assumptions on internal feedback. -/
theorem advanceOne_represents (div : BitVec 71) (d : Rat) (dl : 1/2 ≤ d) (dh : d<1)
    (divRep : d=(div.toNat : Rat)/2^67) (regs : FeedbackRegisters) (s : State)
    (h : Represents div d regs s) :
    Represents div d (advanceOne div (div8Bin d) regs)
      (digit d s (directEstimate regs.pos regs.neg).toInt) := by
  obtain ⟨lo,hi,r,now,_,decode,cur,_⟩ := h
  let k := div8Digit (div8Bin d) (directEstimate regs.pos regs.neg).toInt
  let r' := 8*r-k*div.toNat
  have l : -((2 : Rat)^67-2^58) < (r : Rat) := by grind
  have u : (r : Rat) < (2 : Rat)^67-2^58 := by grind
  have rl : -(2^67-2^58)<r := Rat.intCast_lt_intCast.mp (by
    simpa only [Rat.intCast_neg,Rat.intCast_sub,Rat.intCast_pow,Rat.intCast_ofNat] using l)
  have rh : r<2^67-2^58 := Rat.intCast_lt_intCast.mp (by
    simpa only [Rat.intCast_sub,Rat.intCast_pow,Rat.intCast_ofNat] using u)
  have est := directEstimate_accurate regs.pos regs.neg s r now cur rl rh decode
  have bins := div8Bin_range d dl dh
  have bound := div8_correct _ _ _ _ bins.1 bins.2 lo hi est.1 est.2
  obtain ⟨w,eqn⟩ := rows_wrap regs.pos regs.neg div k r now cur
  refine ⟨bound.1,bound.2,r',w,64*now,?_,eqn,?_⟩
  · change 8*s.remainder-(k : Rat)*d=(r' : Rat)/2^67
    dsimp [r']; simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast]; grind
  · change r'=8*((regs.pos.toNat : Int)-regs.neg.toNat)-(BitVec.ofInt 4 k).toInt*div.toNat+_
    have fits : (BitVec.ofInt 4 k).toInt=k := selected_fits _ _
    rw [fits]; dsimp [r']; grind

private def seedDigit (bin : Fin 64) (input : BitVec 71) : Int :=
  div8Digit bin (directEstimate input 0).toInt

/-- **Source:** Russinoff §§18.1–18.2, the digit computed before the loop.
**Definition:** Initialize the normalized kernel from a scaled unsigned dividend residual, select the first digit, and save both initial and updated rows.
**Rationale:** At the first iterative boundary one arithmetic digit has already been completed.
**Formalization:** The input and divisor ports hold $2^{67}x/8$ and $2^{67}d$ respectively. -/
def loadRows (bin : Fin 64) (input div : BitVec 71) : FeedbackRegisters :=
  let k := seedDigit bin input
  let t := drivenRows input 0 div k
  ⟨t.1,t.2,input,0,BitVec.ofInt 4 k⟩

private def setupMath (x d : Rat) (input : BitVec 71) : State :=
  digit d (divInit x 8) (directEstimate input 0).toInt

private theorem initialize_represents (x d : Rat) (input div : BitVec 71)
    (dl : 1/2 ≤ d) (dh : d<1) (xl : 0<x) (xh : x<2*d)
    (divRep : d=(div.toNat : Rat)/2^67) (inputRep : x/8=(input.toNat : Rat)/2^67) :
    Represents div d (loadRows (div8Bin d) input div) (setupMath x d input) := by
  let k := seedDigit (div8Bin d) input
  let s := divInit x 8
  let r : Int := input.toNat
  let r' := 8*r-k*div.toNat
  have hbound : -(4/7*d) ≤ s.remainder ∧ s.remainder ≤ 4/7*d := by dsimp [s,divInit]; grind
  have seed : s.remainder=(r : Rat)/2^67 := inputRep
  have cur : r = (input.toNat : Int)-(0 : BitVec 71).toNat+2^71*0 := by dsimp [r]; omega
  have l : -((2 : Rat)^67-2^58) < (r : Rat) := by grind
  have h : (r : Rat) < (2 : Rat)^67-2^58 := by grind
  have rl : -(2^67-2^58) < r := Rat.intCast_lt_intCast.mp (by simpa only [Rat.intCast_neg,
    Rat.intCast_sub,Rat.intCast_pow,Rat.intCast_ofNat] using l)
  have rh : r < 2^67-2^58 := Rat.intCast_lt_intCast.mp (by simpa only [
    Rat.intCast_sub,Rat.intCast_pow,Rat.intCast_ofNat] using h)
  have first := directEstimate_accurate input 0 s r 0 cur rl rh seed
  have bins := div8Bin_range d dl dh
  have rb := div8_correct _ _ _ _ bins.1 bins.2 hbound.1 hbound.2 first.1 first.2
  obtain ⟨turn, eqn⟩ := rows_wrap input 0 div k r 0 cur
  refine ⟨rb.1,rb.2,r',turn,0,?_,eqn,?_⟩
  · change 8*s.remainder-(k : Rat)*d = (r' : Rat)/2^67
    dsimp [r']
    simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_ofNat, Rat.intCast_natCast]
    grind
  · change r' = 8*((input.toNat : Int)-(0 : BitVec 71).toNat)-
      (BitVec.ofInt 4 k).toInt*div.toNat+2^68*0
    have fits : (BitVec.ofInt 4 k).toInt=k := selected_fits _ _
    rw [fits]
    dsimp [r',r]; omega

/-- **Source:** Russinoff §§18.1–18.3.
**Definition:** Run the word kernel through any number of iterative clock edges.
**Rationale:** Only the two row pairs and previous signed digit cross the boundary.
**Formalization:** Clock zero observes the end of operand setup. -/
def registersAt (bin : Fin 64) (input div : BitVec 71) : Nat → FeedbackRegisters
  | 0 => loadRows bin input div
  | c+1 => advance div bin (registersAt bin input div c)

/-- **Source:** Russinoff §§18.1–18.3, arithmetic observation of the word kernel.
**Definition:** Observe the signed-digit quotient, place, and residual represented by the selected word-level decisions.
**Rationale:** The mathematical observer permits stating reconstruction and residual bounds throughout the calculation.
**Formalization:** The observer consults the actual registered word history for digit selection. -/
def arithmeticAt (x d : Rat) (input div : BitVec 71) : Nat → State
  | 0 => setupMath x d input
  | c+1 =>
    let regs := registersAt (div8Bin d) input div c
    feedbackCycle d (arithmeticAt x d input div c) regs.pos regs.neg
      regs.olderPos regs.olderNeg div regs.olderDigit.toInt

/-- **Source:** Russinoff §18.3, invariant of Lemma 18.6.
**Statement:** Starting from normalized fixed-point operands, every reachable clock state represents its arithmetic residual and satisfies the radix-8 residual bound.
**Proof:** Prove the representation after setup and preserve it through both digit decisions and both carry-save updates at each clock.
**Formalization:** All word-history premises arise inside the induction. The only assumptions are on the two input encodings and their normalized domain. -/
theorem registersAt_represents (x d : Rat) (input div : BitVec 71)
    (dl : 1/2 ≤ d) (dh : d<1) (xl : 0<x) (xh : x<2*d)
    (divRep : d=(div.toNat : Rat)/2^67) (inputRep : x/8=(input.toNat : Rat)/2^67) (c : Nat) :
    Represents div d (registersAt (div8Bin d) input div c) (arithmeticAt x d input div c) := by
  induction c with
  | zero => exact initialize_represents x d input div dl dh xl xh divRep inputRep
  | succ c ih => exact advance_represents div d dl dh divRep _ _ ih

/-- **Source:** Russinoff §18.3 and Lemma 10.1.
**Statement:** At every paired clock the observed quotient and signed residual reconstruct the original dividend.
**Proof:** Apply the radix-8 conservation identity to setup and twice per subsequent transition.
**Formalization:** This equality holds for every estimate, independently of its accuracy. -/
theorem arithmeticAt_represents (x d : Rat) (input div : BitVec 71) (c : Nat) :
    let s := arithmeticAt x d input div c
    d*s.value + s.place*s.remainder = x := by
  have stable (s : State) (a : Int) :
      d*(digit d s a).value + (digit d s a).place*(digit d s a).remainder =
        d*s.value + s.place*s.remainder := divStep_represents 8 d (by decide) _ _
  induction c with
  | zero =>
    simp only [arithmeticAt, setupMath, stable]
    dsimp [divInit]; grind
  | succ c ih =>
    simp only [arithmeticAt, feedbackCycle, cycle, stable]
    exact ih

/-- **Source:** Russinoff §§18.1–18.3 and Eq. (10.7).
**Statement:** At all word-clock boundaries the exact quotient lies within four sevenths of the current place of the observed quotient, and each new clock divides that place by 64.
**Proof:** Use the reachable residual bound and conservation equation to bound the quotient, then unfold both place updates in each paired clock.
**Formalization:** The estimate circuit may differ from the exact-floor reference in its individual digit choices. -/
theorem arithmeticAt_error (x d : Rat) (input div : BitVec 71)
    (dl : 1/2 ≤ d) (dh : d<1) (xl : 0<x) (xh : x<2*d)
    (divRep : d=(div.toNat : Rat)/2^67) (inputRep : x/8=(input.toNat : Rat)/2^67) (c : Nat) :
    let s := arithmeticAt x d input div c
    s.place = (1/64 : Rat)^c ∧
    s.value-(4/7)*s.place ≤ x/d ∧ x/d ≤ s.value+(4/7)*s.place := by
  have place : (arithmeticAt x d input div c).place = (1/64 : Rat)^c := by
    induction c with
    | zero => change (8/8 : Rat) = (1/64)^0; decide +kernel
    | succ c ih =>
      simp only [arithmeticAt, feedbackCycle, cycle, digit, divStep, ih, Rat.pow_succ]
      grind
  have valid := registersAt_represents x d input div dl dh xl xh divRep inputRep c
  refine ⟨place, quotient_error _ _ _ _ (by grind) ?_ (arithmeticAt_represents _ _ _ _ _)
    ⟨valid.1,valid.2.1⟩⟩
  rw [place]
  exact Rat.pow_nonneg (by decide +kernel)

end FormalArithmetic.Datapath.Radix8
