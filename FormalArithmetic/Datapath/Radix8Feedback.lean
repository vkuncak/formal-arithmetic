import FormalArithmetic.Datapath.Radix8Estimate

/-!
# The radix-8 divider's two estimate paths

A divider that chooses two digits per clock needs information from two
different instants. At the start of the clock it already has the current
positive and negative remainder rows. A ten-bit subtraction estimates
eight times their residual. The next digit needs an estimate of the
updated residual while that update is still in progress. Its prediction
starts from an earlier pair of rows. It shifts their difference, subtracts the older
digit's multiple, and forms two 65-bit rows for the short RS11 adder.
The second short addition takes the new digit's divisor multiple and
produces RS10. These are the two paths analyzed in Russinoff §18.3,
Lemma 18.6(b). The stages inside an iterative clock are combinational.

For $7/8$ divided by $3/4$, the state after setup holds quotient 1 and
remainder $1/8$. With the older $7/64$ initial remainder and setup digit
1, the two estimate paths produce digits 1 and 3. At the next clock
boundary the quotient is $75/64$ and the remainder is $-1/4$.

The theorem `feedbackCycle_bound` starts with the current remainder
decoded at scale $2^{67}$ and checks its consistency with both sets of
word inputs. The signed-wrap count expresses what the older rows say
about the low 68 bits after their update. Multiplication by eight carries
this congruence through the next radix shift. Thus the predicted path
can justify its digit without reading the complete intermediate remainder.
-/

namespace FormalArithmetic.Datapath.Radix8
open FormalArithmetic.SRT

private def sourceRows (p n : BitVec 71) (adjusted : BitVec 65) (carry zero : Bool) : BitVec 65 × BitVec 65 :=
  let pi : BitVec 65 := 8*p.setWidth 65 + 4 + BitVec.ofNat 65 carry.toNat
  let nu : BitVec 65 := 8*(~~~(n.setWidth 65))+4
  if zero then (pi,nu) else
    let sc := Add.compress3 pi nu adjusted
    (sc.1, 2*sc.2)

private theorem compressor65 (a b z : BitVec 65) :
    let sc := Add.compress3 a b z
    sc.1 + 2*sc.2 = a+b+z := by
  have eqn := Add.compress3_correct a b z
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, show (2 : BitVec 65).toNat=2 from rfl]
  omega

/-- **Source:** Russinoff §18.3, Lemma 18.6(b), formation of the two 65-bit rows.
**Definition:** Recoding and a three-input compressor prepare the inputs to the RS11 predictor two digit positions in advance.
**Rationale:** Two low constant bits account for the complement of the negative row. A positive selected digit requires one further complement correction.
**Formalization:** Keep the no-compression branch for a zero digit. -/
def predictionRows (p n div : BitVec 71) (k : Int) : BitVec 65 × BitVec 65 :=
  let carry := decide (0<k)
  let adjusted := BitVec.ofInt 65 (-k*(div.toNat : Int)-carry.toNat)
  sourceRows p n adjusted carry (decide (k=0))

private theorem low_word (p : BitVec 71) : p.setWidth 65 = BitVec.ofInt 65 (p.toNat : Int) := by
  simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat]

/-- **Source:** Russinoff §18.3, residual alignment before ComputeRS11.
**Statement:** The sum of the prediction rows represents the radix-shifted difference minus the selected divisor multiple modulo $2^{65}$.
**Proof:** Use the exact Chapter 8 compressor identity, unfold the low complement bits, and add modulo the fixed output width.
**Formalization:** The statement applies to every signed digit, including zero. -/
theorem predictionRows_sum (p n div : BitVec 71) (k : Int) :
    let rows := predictionRows p n div k
    rows.1 + rows.2 = BitVec.ofInt 65 (8*((p.toNat : Int)-n.toNat)-k*div.toNat) := by
  let carry := decide (0<k)
  let adj := BitVec.ofInt 65 (-k*(div.toNat : Int)-carry.toNat)
  let pi := 8*p.setWidth 65 + 4 + BitVec.ofNat 65 carry.toNat
  let nu := 8*(~~~(n.setWidth 65))+4
  have parts : (predictionRows p n div k).1 + (predictionRows p n div k).2 = pi+nu+adj := by
    by_cases zero : k=0
    · subst k
      change pi+nu=pi+nu+adj
      have az : adj=0 := by simp [adj,carry]
      simp [az]
    · simpa only [predictionRows, sourceRows, decide_eq_true_eq, zero, ite_false] using compressor65 pi nu adj
  change (predictionRows p n div k).1 + (predictionRows p n div k).2 = _
  rw [parts]
  dsimp [pi,nu,adj,carry]
  rw [low_word p,low_word n,BitVec.not_eq_neg_add, ← BitVec.ofInt_neg,
    show (1#65 : BitVec 65)=BitVec.ofInt 65 1 by rfl, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add,
    show (8#65 : BitVec 65) = BitVec.ofInt 65 8 by rfl,
    show (4#65 : BitVec 65) = BitVec.ofInt 65 4 by rfl]
  simp only [← BitVec.ofInt_natCast, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  congr 1
  grind

/-- **Source:** Russinoff §18.3, Lemma 18.6(b), look-ahead estimate from feedback history.
**Definition:** Prepare 65-bit carry-save rows from the older redundant state, compute RS11, and apply the newly selected divisor multiple to obtain RS10.
**Rationale:** The first short adder starts from the state two decisions before the target remainder.
**Formalization:** Both digit choices use the same 71-bit scaled divisor. -/
def predictedEstimate (p n div : BitVec 71) (older recent : Int) : BitVec 10 :=
  let rows := predictionRows p n div older
  let adjusted := BitVec.ofInt 71 (-recent*(div.toNat : Int)-(decide (0<recent)).toNat)
  estimate10 (estimate11 rows.1 rows.2) adjusted

/-- **Source:** Russinoff §18.3, full predictor argument in Lemma 18.6(b).
**Statement:** The look-ahead estimate meets the digit-selector error budget when applied to two radix-8 updates from an older redundant residual.
**Proof:** Use the compressor identity for the older update. A modulus of 65 bits becomes 68 bits under the next radix shift, exactly the period of the table estimate.
**Formalization:** The two completed recurrence updates, modulo the observed 68 low bits, form the interface to the digit history. -/
theorem predictedEstimate_accurate (p n div : BitVec 71) (older recent : Int)
    (s : State) (r wrap : Int)
    (rep : r = 8*(8*((p.toNat : Int)-n.toNat)-older*div.toNat)-recent*div.toNat + 2^68*wrap)
    (low : -(2^67-2^58) < r) (high : r < 2^67-2^58) (decode : s.remainder = (r : Rat)/2^67) :
    Accurate s (predictedEstimate p n div older recent).toInt := by
  let rows := predictionRows p n div older
  let v : Int := 8*((p.toNat : Int)-n.toNat)-older*div.toNat
  let sum : Int := (rows.1.toNat : Int)+rows.2.toNat
  let carry := decide (0<recent)
  let a : Int := -recent*div.toNat-carry.toNat
  let adj := BitVec.ofInt 71 a
  have sumWord := predictionRows_sum p n div older
  change rows.1+rows.2 = BitVec.ofInt 65 v at sumWord
  have raw := congrArg BitVec.toNat sumWord
  simp only [BitVec.toNat_add,BitVec.toNat_ofInt] at raw
  have congruence : sum%2^65 = v%2^65 := by dsimp [sum]; omega
  have av : (adj.toNat : Int) = a%2^71 := by
    simp only [adj,BitVec.toNat_ofInt]; omega
  have A := Int.emod_add_mul_ediv v (2^65)
  have B := Int.emod_add_mul_ediv sum (2^65)
  have C := Int.emod_add_mul_ediv a (2^71)
  change r = 8*v-recent*div.toNat+2^68*wrap at rep
  have adjust : a + carry.toNat = -recent*div.toNat := by dsimp [a]; omega
  rw [Int.neg_mul] at adjust
  let turns := wrap + v/2^65 - sum/2^65 + 8*(a/2^71)
  have rr : r = 8*sum+adj.toNat+carry.toNat+2^68*turns := by dsimp [turns]; omega
  exact lookahead_accurate rows.1 rows.2 adj carry s r turns rr low high decode

private theorem within_estimate_range (d value : Rat) (r : Int)
    (dh : d < 1) (lo : -(4/7*d) ≤ value) (hi : value ≤ 4/7*d)
    (decode : value = (r : Rat) / 2^67) :
    -(2^67-2^58) < r ∧ r < 2^67-2^58 := by
  have l : -((2 : Rat)^67-2^58) < (r : Rat) := by grind
  have h : (r : Rat) < (2 : Rat)^67-2^58 := by grind
  constructor
  · apply Rat.intCast_lt_intCast.mp
    simpa only [Rat.intCast_neg, Rat.intCast_sub, Rat.intCast_pow, Rat.intCast_ofNat] using l
  · apply Rat.intCast_lt_intCast.mp
    simpa only [Rat.intCast_sub, Rat.intCast_pow, Rat.intCast_ofNat] using h

/-- **Source:** Russinoff §§18.1 and 18.3, paired decisions with direct and predicted estimates.
**Definition:** Compute the current direct estimate, select the first digit, and combine the older feedback rows and the selected digit to compute the other estimate.
**Rationale:** A single divisor bin drives both selections while the two estimates come from distinct sets of wires.
**Formalization:** The two row pairs are aligned by the feedback relation in the correctness theorem. -/
def feedbackCycle (d : Rat) (s : State) (p n oldP oldN divisor : BitVec 71) (older : Int) : State :=
  let a := (directEstimate p n).toInt
  let firstDigit := div8Digit (div8Bin d) a
  let b := (predictedEstimate oldP oldN divisor older firstDigit).toInt
  cycle d s a b

/-- **Source:** Russinoff §18.3, Lemma 18.6(a–d).
**Statement:** The two concrete estimator paths preserve the residual bound over a paired clock for all normalized, consistently represented feedback states.
**Proof:** Bound the direct slice using the current rows, apply the digit-selection theorem to the intermediate residual, then scale its radix-8 update to an integer. Substituting the older feedback equation supplies the predictor's required modular input.
**Formalization:** The current and older 71-bit row pairs are related to the same scaled initial residual. Both the weighted divisor and the wrapped histories are explicit. -/
theorem feedbackCycle_bound (d : Rat) (s : State) (p n oldP oldN divisor : BitVec 71)
    (older r wCurrent wOlder : Int)
    (dl : 1/2 ≤ d) (dh : d < 1) (divRep : d=(divisor.toNat : Rat)/2^67)
    (decode : s.remainder=(r : Rat)/2^67)
    (initial : -(4/7*d) ≤ s.remainder ∧ s.remainder ≤ 4/7*d)
    (current : r=(p.toNat : Int)-n.toNat+2^71*wCurrent)
    (history : r=8*((oldP.toNat : Int)-oldN.toNat)-older*divisor.toNat+2^68*wOlder) :
    let t := feedbackCycle d s p n oldP oldN divisor older;
    -(4/7*d) ≤ t.remainder ∧ t.remainder ≤ 4/7*d := by
  let a := (directEstimate p n).toInt
  let k := div8Digit (div8Bin d) a
  let m := digit d s a
  have ⟨rl,rh⟩ := within_estimate_range d s.remainder r dh initial.1 initial.2 decode
  have first := directEstimate_accurate p n s r wCurrent current rl rh decode
  have bins := div8Bin_range d dl dh
  have mid := div8_correct _ _ _ _ bins.1 bins.2 initial.1 initial.2 first.1 first.2
  change -(4/7*d) ≤ m.remainder ∧ m.remainder ≤ 4/7*d at mid
  let r' := 8*r-k*divisor.toNat
  have updated : m.remainder = (r' : Rat)/2^67 := by
    change 8*s.remainder-(k : Rat)*d = _
    dsimp [r']
    simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_ofNat, Rat.intCast_natCast]
    grind
  have ⟨ml,mh⟩ := within_estimate_range d m.remainder r' dh mid.1 mid.2 updated
  have lifted : r' = 8*(8*((oldP.toNat : Int)-oldN.toNat)-older*divisor.toNat)
      -k*divisor.toNat+2^68*(8*wOlder) := by
    dsimp [r']; grind
  have second := predictedEstimate_accurate oldP oldN divisor older k m r' (8*wOlder) lifted ml mh updated
  exact cycle_bound d dl dh s a _ initial first second

#guard (feedbackCycle (3/4) (div8 (7/8) (3/4) 1) (BitVec.ofNat 71 (2^64)) 0
    (BitVec.ofNat 71 (7*2^61)) 0 (BitVec.ofNat 71 (3*2^65)) 1) =
      (⟨75/64, 1/64, -1/4⟩ : State)

end FormalArithmetic.Datapath.Radix8
