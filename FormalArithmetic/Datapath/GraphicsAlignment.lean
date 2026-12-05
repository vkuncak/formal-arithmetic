import FormalArithmetic.Datapath.GraphicsFMA
import FormalArithmetic.Add.LeadingZero

/-!
# Graphics FMA alignment, magnitude, and leading-zero prediction

After a product and an addend nearly cancel, which sign belongs on
the small result? The datapath places the term with the greater exponent
first, but the product can have its leading one in either of two bit
positions. Exponent order alone therefore leaves the magnitude order
undecided near cancellation. Both unsigned significands enter the add
path on 48-bit ports with a common bias. The two extra positions in
the alignment retain quarter units of the selected exponent's scale.

The smaller-exponent significand is shifted right with a sticky flag
for any discarded bit. Both adder inputs contain a high bias bit.
Subtraction complements the input for the first operand, so the
carry-out before incrementing tells which way the magnitude must be
taken. An all-propagate word is the severe-cancellation case. The
discarded bits affect whether the complement or its successor gives the
integer part of the magnitude.
-/

set_option autoImplicit false

namespace FormalArithmetic.Datapath

open FormalArithmetic.Float FormalArithmetic.Add

/-- **Source:** Russinoff, §22.4, Lemma 22.8 and the companion `computeAddends`.
**Definition:** The two biased 52-bit operands, with the alignment sticky flag.
**Rationale:** The biased addition exposes the sign by its high carry.
**Formalization:** Both significands are extended by two places before the smaller
one is shifted right. The exponent difference is supplied directly. -/
def graphicsAlignedAddends (large small : BitVec 48) (distance : Nat) (sub : Bool) :
    BitVec 52 × BitVec 52 × Bool :=
  let right := (4 * small.toNat) >>> distance
  let left := BitVec.ofNat 52 (2^51 + 4 * large.toNat)
  (BitVec.ofNat 52 (2^51 + right), if sub then ~~~left else left,
    decide (4 * small.toNat % 2^distance ≠ 0))

/-- **Source:** Russinoff, §22.4, Lemma 22.13 and the companion `computeSum`.
**Definition:** Retain the low 51 bits, the result sign, and the severe-cancellation flag.
**Rationale:** The Han–Carlson carry with zero carry-in determines whether to complement
the sum. Subtraction inserts a carry when the smaller operand's tail is nonzero or
when the unbiased sum reverses the operand order.
**Formalization:** The conjunction of all propagate bits is the all-ones test of
the generate/propagate input word. -/
def graphicsAlignedMagnitude (x y : BitVec 52) (sub largeNegative sticky : Bool) :
    BitVec 51 × Bool × Bool :=
  let toggle := !(graphicsAdd52 x y false).2
  let severe := (x ^^^ y) == ~~~(0#52)
  let inc := sub && (!toggle || sticky)
  let sum := (graphicsAdd52 x y inc).1.setWidth 51
  (if toggle then ~~~sum else sum, largeNegative ^^ (sub && !toggle) ^^ severe, severe)

private theorem graphicsAdd52_carry (x y : BitVec 52) (inc : Bool) :
    (graphicsAdd52 x y inc).2 = decide (2^52 ≤ x.toNat + y.toNat + inc.toNat) := by
  have h := graphicsAdd52_correct x y inc
  have lim := (graphicsAdd52 x y inc).1.isLt
  cases hc : (graphicsAdd52 x y inc).2 <;>
    simp only [hc, Bool.toNat_true, Bool.toNat_false, Nat.mul_one, Nat.mul_zero, Nat.add_zero,
      Nat.reducePow] at h lim ⊢
  · exact (decide_eq_false (by omega)).symm
  · exact (decide_eq_true (by omega)).symm

private theorem graphicsAdd52_low (x y : BitVec 52) (inc : Bool) :
    ((graphicsAdd52 x y inc).1.setWidth 51).toNat =
      (x.toNat + y.toNat + inc.toNat) % 2^51 := by
  rw [BitVec.toNat_setWidth, graphicsAdd52_correct x y inc]
  cases (graphicsAdd52 x y inc).2 <;> simp <;> omega

private theorem graphicsSevere (x y : BitVec 52) :
    ((x ^^^ y) == ~~~(0#52)) = decide (x.toNat + y.toNat = 2^52 - 1) := by
  have heq : x ^^^ y = ~~~(0#52) ↔ y = ~~~x := by
    rw [← BitVec.not_inj, BitVec.not_not, BitVec.not_xor_right, BitVec.xor_eq_zero_iff]
    rw [← BitVec.not_inj, BitVec.not_not, eq_comm]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, heq]
  constructor
  · rintro rfl
    rw [BitVec.toNat_not]
    have := x.isLt
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_not]
    omega

private theorem graphicsAlignedAddends_values (large small : BitVec 48) (distance : Nat)
    (sub : Bool) :
    let (x, y, sticky) := graphicsAlignedAddends large small distance sub
    let left := 4 * large.toNat
    let right := (4 * small.toNat) / 2^distance
    x.toNat = 2^51 + right ∧
      y.toNat = (if sub then 2^51 - left - 1 else 2^51 + left) ∧
      sticky = decide (4 * small.toNat % 2^distance ≠ 0) := by
  have hl := large.isLt
  have hr := small.isLt
  have hq := Nat.div_le_self (4 * small.toNat) (2^distance)
  simp only [graphicsAlignedAddends, Nat.shiftRight_eq_div_pow]
  have fitL : 2^51 + 4 * large.toNat < 2^52 := by omega
  have fitR : 2^51 + 4 * small.toNat / 2^distance < 2^52 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fitR]
  refine ⟨rfl, ?_, trivial⟩
  cases sub
  · exact Nat.mod_eq_of_lt fitL
  · rw [ite_eq_left rfl, ite_eq_left rfl, BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fitL]
    omega

private theorem graphicsAlignedMagnitude_values (large small : BitVec 48) (distance : Nat)
    (sub largeNegative : Bool) :
    let inputs := graphicsAlignedAddends large small distance sub
    let sticky := inputs.2.2
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 sub largeNegative sticky
    let left := 4 * large.toNat
    let right := (4 * small.toNat) / 2^distance
    result.1.toNat = (if sub then
      if left < right then right - left
      else if left = right && sticky then 2^51 - 1 else left - right - sticky.toNat
      else left + right) ∧
    result.2.1 = (largeNegative ^^ (sub && decide (left ≤ right))) ∧
    result.2.2 = (sub && decide (left = right)) := by
  let l := 4 * large.toNat
  let q := 4 * small.toNat / 2^distance
  let operands := graphicsAlignedAddends large small distance sub
  let x := operands.1
  let y := operands.2.1
  let sticky := operands.2.2
  obtain ⟨hx, hy, _⟩ := graphicsAlignedAddends_values large small distance sub
  change x.toNat = 2^51 + q at hx
  change y.toNat = (if sub then 2^51 - l - 1 else 2^51 + l) at hy
  have hl' := large.isLt
  have hq' := small.isLt
  have bound := Nat.div_le_self (4 * small.toNat) (2^distance)
  have hl : l < 2^50 := by dsimp [l]; omega
  have hq : q < 2^50 := by dsimp [q]; omega
  change
    (if !(graphicsAdd52 x y false).2 then ~~~((graphicsAdd52 x y
        (sub && (!!(graphicsAdd52 x y false).2 || sticky))).1.setWidth 51)
      else (graphicsAdd52 x y (sub && (!!(graphicsAdd52 x y false).2 || sticky))).1.setWidth 51).toNat =
      (if sub then if l < q then q - l
        else if l = q && sticky then 2^51 - 1 else l - q - sticky.toNat else l + q) ∧
    (largeNegative ^^ (sub && !!(graphicsAdd52 x y false).2) ^^ ((x ^^^ y) == ~~~0#52)) =
      (largeNegative ^^ (sub && decide (l ≤ q))) ∧
    ((x ^^^ y) == ~~~0#52) = (sub && decide (l = q))
  simp only [Bool.not_not, graphicsAdd52_carry x y false, Bool.toNat_false, Nat.add_zero,
    graphicsSevere, hx, hy]
  cases sub
  · simp only [Bool.false_eq_true, ite_false, Bool.false_and]
    have carry : 2^52 ≤ 2^51 + q + (2^51 + l) := by
      change 2^51 + 2^51 ≤ _
      exact Nat.add_le_add (Nat.le_add_right ..) (Nat.le_add_right ..)
    have nonsevere : 2^51 + q + (2^51 + l) ≠ 2^52 - 1 := by omega
    simp only [carry, nonsevere, decide_true, decide_false, Bool.not_true, Bool.false_eq_true,
      ite_false, Bool.xor_false, and_true]
    rw [graphicsAdd52_low, hx, hy]
    simp only [Bool.false_eq_true, ite_false, Bool.toNat_false, Nat.add_zero]
    have eq : 2^51 + q + (2^51 + l) = (l + q) + 2 * 2^51 := by omega
    rw [eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : l + q < 2^51)]
  · simp only [ite_true, Bool.true_and]
    by_cases bigger : l < q
    · have carry : 2^52 ≤ 2^51 + q + (2^51 - l - 1) := by omega
      have none : 2^51 + q + (2^51 - l - 1) ≠ 2^52 - 1 := by omega
      simp only [carry, none, decide_true, decide_false, Bool.not_true, Bool.false_eq_true, ite_false,
        Bool.true_or, Bool.xor_false, bigger, Nat.le_of_lt bigger, ite_true, and_true, show l ≠ q by omega]
      rw [graphicsAdd52_low, hx, hy]
      simp only [ite_true, Bool.toNat_true]
      have eq : 2^51 + q + (2^51 - l - 1) + 1 = (q - l) + 2 * 2^51 := by omega
      rw [eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : q - l < 2^51)]
    · by_cases equal : l = q
      · have nocarry : ¬ 2^52 ≤ 2^51 + q + (2^51 - l - 1) := by omega
        have severe : 2^51 + q + (2^51 - l - 1) = 2^52 - 1 := by omega
        rw [decide_eq_false nocarry, decide_eq_true severe]
        simp only [Bool.not_false, ite_true, Bool.false_or, Bool.xor_false, equal, Nat.le_refl,
          Nat.lt_irrefl, Nat.sub_self, Bool.true_and, decide_true, ite_false, and_true]
        rw [BitVec.toNat_not, graphicsAdd52_low, hx, hy]
        simp only [ite_true]
        cases sticky
        · simp only [Bool.toNat_false, Nat.add_zero]
          rw [show 2^51 + q + (2^51 - l - 1) = (2^51 - 1) + 1 * 2^51 by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by decide : 2^51 - 1 < (2^51 : Nat))]
          decide
        · simp only [Bool.toNat_true]
          rw [show 2^51 + q + (2^51 - l - 1) + 1 = (2^52 : Nat) by omega]
          decide
      · have nocarry : ¬ 2^52 ≤ 2^51 + q + (2^51 - l - 1) := by omega
        have nosevere : 2^51 + q + (2^51 - l - 1) ≠ 2^52 - 1 := by omega
        have lower : ¬ l ≤ q := by omega
        simp only [nocarry, nosevere, decide_false, Bool.not_false, ite_true, Bool.false_or,
          Bool.xor_false, lower, ite_false, bigger, equal, Bool.false_and, Bool.false_eq_true, and_true]
        rw [BitVec.toNat_not, graphicsAdd52_low, hx, hy]
        simp only [ite_true]
        have st : sticky.toNat ≤ 1 := by cases sticky <;> decide
        have dlt : l - q < 2^50 := Nat.lt_of_le_of_lt (Nat.sub_le ..) hl
        have eq : 2^51 + q + (2^51 - l - 1) + sticky.toNat =
            (2^51 - (l - q) - 1 + sticky.toNat) + 1 * 2^51 := by omega
        rw [eq, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega : 2^51 - (l - q) - 1 + sticky.toNat < 2^51)]
        omega

/-- **Source:** Russinoff, §22.4, Lemmas 22.8, 22.13 and 22.15.
**Statement:** Same-sign addition retains the sum of the extended coefficients
after shifting the smaller-exponent operand. Its sign is the common sign and
the severe-cancellation flag is clear.
**Proof:** Specialize the biased addition's carry and magnitude equations.
**Formalization:** The first coefficient bounds the magnitude from below,
even when every bit of the second coefficient is shifted out. -/
theorem graphicsAlignedMagnitude_add (large small : BitVec 48) (distance : Nat)
    (negative : Bool) :
    let inputs := graphicsAlignedAddends large small distance false
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 false negative inputs.2.2
    result.1.toNat = 4 * large.toNat + 4 * small.toNat / 2^distance ∧
      result.2.1 = negative ∧ result.2.2 = false := by
  simpa only [Bool.false_eq_true, ite_false, Bool.false_and, Bool.xor_false] using
    graphicsAlignedMagnitude_values large small distance false negative

private theorem natAbs_difference (a b : Nat) (h : b ≤ a) :
    ((a : Int) - b).natAbs = a - b := by
  rw [← Int.ofNat_sub h, Int.natAbs_natCast]

private theorem natAbs_reverse (a b : Nat) (h : a ≤ b) :
    ((a : Int) - b).natAbs = b - a := by
  rw [← Int.natAbs_neg, Int.neg_sub]
  exact natAbs_difference b a h

private theorem graphicsNumerator (l q r d : Nat) (sub : Bool)
    (hd : 0 < d) (hr : r < d) :
    let exact : Int := if sub then (l * d : Nat) - ((q * d + r : Nat) : Int)
      else ((l * d + (q * d + r) : Nat) : Int)
    let truncated := if sub then
      if l < q then q - l else if l = q then 0 else l - q - (decide (r ≠ 0)).toNat
      else l + q
    truncated * d ≤ exact.natAbs ∧ exact.natAbs < (truncated + 1) * d ∧
      (truncated * d = exact.natAbs ↔ r = 0) ∧
      (exact ≠ 0 → decide (exact < 0) = (sub && decide (l ≤ q))) := by
  cases sub
  · simp only [Bool.false_eq_true, ite_false, Int.natAbs_natCast, Nat.add_mul,
      Nat.one_mul, Bool.false_and]
    exact ⟨by omega, by omega, by omega, fun _ => decide_eq_false (by omega)⟩
  · simp only [ite_true, Bool.true_and]
    by_cases hl : l ≤ q
    · have hmul := Nat.mul_le_mul_right d hl
      have h : l * d ≤ q * d + r := by omega
      rw [natAbs_reverse _ _ h]
      have subeq : (q * d + r) - l * d = (q - l) * d + r := by
        rw [Nat.sub_mul]
        omega
      rw [subeq]
      have order : (if l < q then q - l
          else if l = q then 0 else l - q - (decide (r ≠ 0)).toNat) = q - l := by
        by_cases lt : l < q
        · rw [ite_eq_left lt]
        · have eq : l = q := by omega
          simp [eq]
      rw [order, Nat.add_mul, Nat.one_mul, decide_eq_true hl]
      exact ⟨by omega, by omega, by omega, fun hne => decide_eq_true (by omega)⟩
    · have hl' : q + 1 ≤ l := by omega
      have hmul := Nat.mul_le_mul_right d hl'
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have h : q * d + r ≤ l * d := by omega
      rw [natAbs_difference _ _ h]
      have subeq : l * d - (q * d + r) = (l - q) * d - r := by
        rw [Nat.sub_mul]
        omega
      rw [subeq]
      simp only [show ¬l < q by omega, show l ≠ q by omega, ite_false,
        decide_eq_false hl]
      by_cases hz : r = 0
      · simp only [hz, ne_eq, not_true_eq_false, decide_false, Bool.toNat_false,
          Nat.sub_zero, Nat.add_mul, Nat.one_mul]
        exact ⟨Nat.le_refl _, by omega, by simp, fun _ => decide_eq_false (by omega)⟩
      · rw [decide_eq_true hz]
        simp only [Bool.toNat_true, Nat.add_mul, Nat.one_mul]
        have diff : 1 ≤ l - q := by omega
        have shift : (l - q - 1) * d = (l - q) * d - d := by rw [Nat.sub_mul, Nat.one_mul]
        have full := Nat.mul_le_mul_right d diff
        rw [Nat.one_mul] at full
        rw [shift]
        exact ⟨by omega, by omega, by omega, fun _ => decide_eq_false (by omega)⟩

/-- **Source:** Russinoff, §22.4, Lemmas 22.8 and 22.13–22.16.
**Statement:** The aligned sum magnitude is the floor of the exact magnitude on
the adder grid, with the correct sign when the sum is nonzero. The sticky flag
is clear exactly when the magnitude is integral.
**Proof:** Divide the smaller significand's extended coefficient by the alignment
power of two and use the carry, complement, and increment cases. In the
severe case the magnitude lies below one grid unit and takes the bypass.
**Formalization:** Express the interval using integers on the finer grid, so that
the theorem concerns the full discarded tail even when the right shifter has
no retained bits. -/
theorem graphicsAlignedMagnitude_correct (large small : BitVec 48) (distance : Nat)
    (sub largeNegative : Bool) :
    let inputs := graphicsAlignedAddends large small distance sub
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 sub largeNegative inputs.2.2
    let magnitude := if result.2.2 then 0 else result.1.toNat
    let weight := 2^distance
    let largeAligned := 4 * large.toNat * weight
    let smallAligned := 4 * small.toNat
    let exact : Int := if sub then (largeAligned : Int) - smallAligned
      else ((largeAligned + smallAligned : Nat) : Int)
    magnitude * weight ≤ exact.natAbs ∧ exact.natAbs < (magnitude + 1) * weight ∧
      (magnitude * weight = exact.natAbs ↔ inputs.2.2 = false) ∧
      (exact ≠ 0 → result.2.1 = (largeNegative ^^ decide (exact < 0))) := by
  let l := 4 * large.toNat
  let d := 2^distance
  let q := (4 * small.toNat) / d
  let r := (4 * small.toNat) % d
  let inputs := graphicsAlignedAddends large small distance sub
  let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 sub largeNegative inputs.2.2
  have repr : 4 * small.toNat = q * d + r := by
    simpa only [q, r, Nat.mul_comm _ d, Nat.add_comm] using (Nat.mod_add_div (4 * small.toNat) d).symm
  have hd : 0 < d := Nat.two_pow_pos distance
  have hr : r < d := Nat.mod_lt _ hd
  have sticky : inputs.2.2 = decide (r ≠ 0) := rfl
  obtain ⟨mag, neg, sev⟩ := graphicsAlignedMagnitude_values large small distance sub largeNegative
  change result.1.toNat = (if sub then if l < q then q - l
    else if l = q && inputs.2.2 then 2^51 - 1 else l - q - inputs.2.2.toNat else l + q) at mag
  change result.2.1 = (largeNegative ^^ (sub && decide (l ≤ q))) at neg
  change result.2.2 = (sub && decide (l = q)) at sev
  have trunc : (if result.2.2 then 0 else result.1.toNat) =
      (if sub then if l < q then q - l else if l = q then 0 else l - q - (decide (r ≠ 0)).toNat
      else l + q) := by
    rw [sev, mag, sticky]
    cases sub <;> simp <;> split <;> rename_i h
    · simp [h]
    · simp [h]
  have ⟨lower, upper, exactness, sign⟩ := graphicsNumerator l q r d sub hd hr
  let exact : Int := if sub then ((l * d : Nat) : Int) - ((4 * small.toNat : Nat) : Int)
    else ((l * d + 4 * small.toNat : Nat) : Int)
  rw [← repr] at lower upper exactness sign
  change (if result.2.2 then 0 else result.1.toNat) * d ≤ exact.natAbs ∧
    exact.natAbs < ((if result.2.2 then 0 else result.1.toNat) + 1) * d ∧
    ((if result.2.2 then 0 else result.1.toNat) * d = exact.natAbs ↔ inputs.2.2 = false) ∧
    (exact ≠ 0 → result.2.1 = (largeNegative ^^ decide (exact < 0)))
  rw [trunc, neg, sticky]
  refine ⟨lower, upper, exactness.trans ?_, ?_⟩
  · simp
  · intro hn
    rw [sign hn]

/-!
## Predict and clamp the normalization shift

The two-order predictor of §8.3 produces 51 comparison bits. The
graphics path uses the upper 50 of them: each retained bit compares
a pair of adjacent continuation tests. Padding the result to 77 bits
makes the leading-zero count target position 76. When the exponent is
close to the subnormal range, a marker at position `972 - sumExp`
limits the shift to `sumExp - 896`. If the predicted shift moves the
magnitude's leading bit into position 77, the datapath subtracts one
from the prediction.
-/

/-- **Source:** Russinoff, §22.4, Lemma 22.19 and the companion `LZA52`.
**Definition:** Retain the upper 50 bits of the unknown-order comparison mask.
**Rationale:** Indexing adjacent windows from their lower end shifts the
Chapter 8 pattern by one.
**Formalization:** The extracted slice is positions 50 through 1. -/
def graphicsLZAMask (x y : BitVec 52) : BitVec 50 :=
  (graphicsPredict x y).extractLsb' 1 50

private theorem graphicsLZAMask_value (x y : BitVec 52) :
    (graphicsLZAMask x y).toNat = (graphicsPredict x y).toNat / 2 := by
  have h := (graphicsPredict x y).isLt
  unfold graphicsLZAMask
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_one,
    Nat.mod_eq_of_lt (by omega)]

private theorem graphicsLZA_log2_div_two (n : Nat) (h : 2 ≤ n) :
    0 < n / 2 ∧ (n / 2).log2 + 1 = n.log2 := by
  have hn : n ≠ 0 := by omega
  have hq : n / 2 ≠ 0 := by omega
  have epos : 1 ≤ n.log2 := (Nat.le_log2 hn).mpr h
  obtain ⟨lo, hi⟩ := (Nat.log2_eq_iff hn).mp rfl
  rw [show n.log2 = (n.log2 - 1) + 1 by omega, Nat.pow_succ] at lo
  have hp : 2 ^ (n.log2 - 1 + 1) * 2 = 2 ^ (n.log2 + 1) := by
    rw [show n.log2 - 1 + 1 = n.log2 by omega, Nat.pow_succ]
  rw [← hp] at hi
  have bounds : (n / 2).log2 = n.log2 - 1 :=
    (Nat.log2_eq_iff hq).mpr ⟨by omega, by omega⟩
  omega

/-- **Source:** Russinoff, §22.4, Lemmas 22.13 and 22.19, and Chapter 8, Lemma 8.28.
**Statement:** In a nonsevere subtraction with nonzero integer magnitude, a zero
graphics mask means that the magnitude is one. Otherwise the leading bit of
the mask is either the magnitude's leading bit or one below it.
**Proof:** The two biased operands give a high propagate bit. Above and below
the carry threshold, apply the relevant side of the Chapter 8 anticipation
bound. The two adjacent sums give a Chapter 8 mask of one, which disappears
when dropping its low bit.
**Formalization:** Both orders of the exact significands use the same mask. -/
theorem graphicsLZAMask_subtract (large small : BitVec 48) (distance : Nat) (largeNegative : Bool) :
    let inputs := graphicsAlignedAddends large small distance true
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 true largeNegative inputs.2.2
    let mask := (graphicsLZAMask inputs.1 inputs.2.1).toNat
    result.2.2 = false → result.1.toNat ≠ 0 →
      (mask = 0 ∧ result.1.toNat = 1) ∨
        (mask ≠ 0 ∧ mask.log2 ≤ result.1.toNat.log2 ∧ result.1.toNat.log2 ≤ mask.log2 + 1) := by
  intro inputs result mask nonsevere nonzero
  let x := inputs.1
  let y := inputs.2.1
  let s := x.toNat + y.toNat
  let l := 4 * large.toNat
  let q := 4 * small.toNat / 2^distance
  obtain ⟨hx, hy, _⟩ := graphicsAlignedAddends_values large small distance true
  change x.toNat = 2^51 + q at hx
  change y.toNat = 2^51 - l - 1 at hy
  obtain ⟨mag, _, severe⟩ := graphicsAlignedMagnitude_values large small distance true largeNegative
  change result.1.toNat = (if l < q then q - l
    else if l = q && inputs.2.2 then 2^51 - 1 else l - q - inputs.2.2.toNat) at mag
  change result.2.2 = decide (l = q) at severe
  have dne : l ≠ q := by
    intro he
    rw [decide_eq_true he] at severe
    rw [nonsevere] at severe
    contradiction
  have hl : l < 2^50 := by have := large.isLt; dsimp [l]; omega
  have hq : q < 2^50 := by
    have := small.isLt
    have := Nat.div_le_self (4 * small.toNat) (2^distance)
    dsimp [q]
    omega
  have st : inputs.2.2.toNat ≤ 1 := by cases inputs.2.2 <;> decide
  have headX : x.msb = true := by
    apply BitVec.msb_eq_true_iff_two_mul_ge.mpr
    have h : 2^51 ≤ x.toNat := hx ▸ Nat.le_add_right _ q
    omega
  have headY : y.msb = false := by
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    rw [hy]
    omega
  have head : (x ^^^ y).msb = true := by simp [headX, headY]
  change (graphicsLZAMask x y).toNat = 0 ∧ _ ∨
    (graphicsLZAMask x y).toNat ≠ 0 ∧
      (graphicsLZAMask x y).toNat.log2 ≤ result.1.toNat.log2 ∧
      result.1.toNat.log2 ≤ (graphicsLZAMask x y).toNat.log2 + 1
  rw [graphicsLZAMask_value]
  have bound := unorderedSumPredictor_correct (w := 51) x y head
  have adjacent : s = 2^52 ∨ s = 2^52 - 2 → (graphicsPredict x y).toNat = 1 :=
    (unorderedSumPredictor_cancellation (w := 51) x y).2 (by decide)
  by_cases order : l < q
  · rw [ite_eq_left order] at mag
    by_cases h : s = 2^52
    · refine Or.inl ⟨by rw [adjacent (.inl h)], ?_⟩
      rw [mag]
      dsimp only [s] at h
      omega
    · have high : 2^52 < s := by dsimp [s]; omega
      obtain ⟨pos, _, detail⟩ := bound.1 high
      change 2 ≤ (graphicsPredict x y).toNat at pos
      change (graphicsPredict x y).toNat.log2 - 1 ≤ (s - 2^52 + 1).log2 ∧
        (s - 2^52 + 1).log2 ≤ (graphicsPredict x y).toNat.log2 at detail
      have mEq : result.1.toNat = s - 2^52 + 1 := by rw [mag]; dsimp [s]; omega
      rw [← mEq] at detail
      obtain ⟨maskPos, e⟩ := graphicsLZA_log2_div_two _ pos
      exact Or.inr ⟨Nat.ne_of_gt maskPos, by omega, by omega⟩
  · have low : q < l := by omega
    simp only [order, ite_false, dne, decide_false, Bool.false_and, Bool.false_eq_true] at mag
    by_cases h : s = 2^52 - 2
    · refine Or.inl ⟨by rw [adjacent (.inr h)], ?_⟩
      dsimp only [s] at h
      omega
    · have lower : s < 2^52 - 2 := by dsimp [s]; omega
      obtain ⟨pos, detail0, detail1⟩ := bound.2 lower
      change 2 ≤ (graphicsPredict x y).toNat at pos
      have magCases : result.1.toNat = 2^52 - 2 - s ∨
          result.1.toNat = 2^52 - 2 - s + 1 := by dsimp only [s]; omega
      have detail : (graphicsPredict x y).toNat.log2 - 1 ≤ result.1.toNat.log2 ∧
          result.1.toNat.log2 ≤ (graphicsPredict x y).toNat.log2 := by
        rcases magCases with he | he
        · rw [he]; exact detail0
        · rw [he]; exact detail1
      obtain ⟨maskPos, e⟩ := graphicsLZA_log2_div_two _ pos
      exact Or.inr ⟨Nat.ne_of_gt maskPos, by omega, by omega⟩

/-- **Source:** Russinoff, §22.4, Lemma 22.19 and the companion `LZA52`.
**Definition:** The 77-bit mask with its exponent-dependent marker.
**Rationale:** A marker prevents shifting past the smallest normal exponent.
**Formalization:** For exponents at least 896, the inserted bit is within
the mask width. -/
def graphicsLZAVector (mask : BitVec 50) (sumExp : Nat) : BitVec 77 :=
  mask.setWidth 77 ||| if sumExp ≤ 971 then BitVec.twoPow 77 (972 - sumExp) else 0

/-- **Source:** Russinoff, §22.4, Lemma 22.19 and the companion `CLZ77`.
**Definition:** Count the initial predicted shifts with the 128-leaf leading-zero tree.
**Rationale:** Low-end zero padding changes neither the leading zeros nor the marker's effect.
**Formalization:** Appending 51 zeros yields the tree input width. -/
def graphicsLZA77 (mask : BitVec 50) (sumExp : Nat) : BitVec 7 :=
  (leadingZeroTree 7 (graphicsLZAVector mask sumExp ++ 0#51)).2

/-- **Source:** Russinoff, §22.4, Lemma 22.19.
**Definition:** Shift the magnitude and correct the prediction with the top bit.
**Rationale:** Bit 77 records a shift one place too far.
**Formalization:** The hardware keeps the shifted 78-bit word and adjusts the count
for exponent arithmetic and subsequent bit slicing. -/
def graphicsNormalize (magnitude : BitVec 51) (mask : BitVec 50) (sumExp : Nat) :
    BitVec 78 × Bool × Nat :=
  let count := (graphicsLZA77 mask sumExp).toNat
  let shifted := magnitude.setWidth 78 <<< count
  (shifted, shifted.msb, if shifted.msb then count - 1 else count)

private theorem graphicsLog2_or (a b : Nat) (hn : a ||| b ≠ 0) :
    (a ||| b).log2 = max a.log2 b.log2 := by
  apply (Nat.log2_eq_iff hn).mpr
  have upper (x : Nat) : x < 2 ^ (x.log2 + 1) := by
    by_cases hx : x = 0
    · simp [hx]
    · exact ((Nat.log2_eq_iff hx).mp rfl).2
  have side : (a ≠ 0 ∧ max a.log2 b.log2 = a.log2) ∨
      (b ≠ 0 ∧ max a.log2 b.log2 = b.log2) := by
    by_cases h : a.log2 ≤ b.log2
    · by_cases hb : b = 0
      · have ha : a ≠ 0 := by simpa [hb] using hn
        exact .inl ⟨ha, Nat.max_eq_left (by simp [hb])⟩
      · exact .inr ⟨hb, Nat.max_eq_right h⟩
    · exact .inl ⟨by intro ha; simp [ha] at h, Nat.max_eq_left (by omega)⟩
  constructor
  · rcases side with ⟨ha, he⟩ | ⟨hb, he⟩
    · rw [he]
      exact Nat.ge_two_pow_of_testBit (by rw [Nat.testBit_or, Nat.testBit_log2 ha]; simp)
    · rw [he]
      exact Nat.ge_two_pow_of_testBit (by rw [Nat.testBit_or, Nat.testBit_log2 hb]; simp)
  · exact Nat.or_lt_two_pow
      (Nat.lt_of_lt_of_le (upper a) (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.lt_of_lt_of_le (upper b) (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem graphicsLZAVector_info (mask : BitVec 50) (sumExp : Nat)
    (inRange : 896 ≤ sumExp) (markerOrMask : sumExp ≤ 971 ∨ mask.toNat ≠ 0) :
    (graphicsLZAVector mask sumExp).toNat ≠ 0 ∧
      (graphicsLZAVector mask sumExp).toNat.log2 = max mask.toNat.log2 (972 - sumExp) := by
  unfold graphicsLZAVector
  simp only [BitVec.toNat_or, BitVec.toNat_setWidth_of_le (by decide : 50 ≤ 77)]
  by_cases hc : sumExp ≤ 971
  · rw [ite_eq_left hc, BitVec.toNat_twoPow_of_lt (by omega : 972 - sumExp < 77)]
    have nz : mask.toNat ||| 2^(972 - sumExp) ≠ 0 := fun h =>
      (Nat.ne_of_gt (Nat.two_pow_pos _)) (Nat.or_eq_zero_iff.mp h).2
    exact ⟨nz, by rw [graphicsLog2_or _ _ nz, Nat.log2_two_pow]⟩
  · rw [ite_eq_right hc, show (0 : BitVec 77).toNat = 0 by decide, Nat.or_zero]
    exact ⟨markerOrMask.resolve_left hc, by rw [show 972 - sumExp = 0 by omega, Nat.max_zero]⟩

private theorem graphicsNormalize_window (magnitude : BitVec 51) (count : Nat)
    (nonzero : magnitude.toNat ≠ 0) (window : magnitude.toNat.log2 + count ≤ 77) :
    let shifted := magnitude.setWidth 78 <<< count
    shifted.toNat = magnitude.toNat * 2^count ∧
      shifted.msb = decide (magnitude.toNat.log2 + count = 77) := by
  obtain ⟨lo, hi⟩ := (Nat.log2_eq_iff nonzero).mp rfl
  have low := Nat.mul_le_mul_right (2^count) lo
  have high := Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos count)
  rw [← Nat.pow_add] at low high
  have fit : magnitude.toNat * 2^count < 2^78 :=
    Nat.lt_of_lt_of_le high (Nat.pow_le_pow_right (by decide) (by omega))
  let shifted := magnitude.setWidth 78 <<< count
  have value : shifted.toNat = magnitude.toNat * 2^count := by
    simp only [shifted, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le (by decide : 51 ≤ 78),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt fit]
  change shifted.toNat = magnitude.toNat * 2^count ∧
    shifted.msb = decide (magnitude.toNat.log2 + count = 77)
  refine ⟨value, Bool.eq_iff_iff.mpr ?_⟩
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_last, decide_eq_true_eq, decide_eq_true_eq, value]
  constructor
  · intro top
    by_cases same : magnitude.toNat.log2 + count = 77
    · exact same
    · have bound := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show magnitude.toNat.log2 + 1 + count ≤ 77 by omega)
      exact False.elim ((Nat.not_le_of_gt (Nat.lt_of_lt_of_le high bound)) top)
  · intro matched
    have : 2 ^ (magnitude.toNat.log2 + count) = 2^77 := congrArg (fun n : Nat => (2 : Nat)^n) matched
    omega

/-- **Source:** Russinoff, §22.4, Lemma 22.19.
**Statement:** If the magnitude is nonzero and the raw mask anticipates its leading
one within one place, the corrected hardware shift normalizes to position 76
or stops exactly at the exponent clamp.
**Proof:** The inserted bit caps the predicted count. The leading-zero tree counts
the padded mask, and the top bit of the widened shift detects precisely the
one-place overestimate.
**Formalization:** The zero raw mask is allowed for a magnitude of one if the
exponent clamp supplies the mask's set bit. -/
theorem graphicsNormalize_correct (magnitude : BitVec 51) (mask : BitVec 50) (sumExp : Nat)
    (nonzero : magnitude.toNat ≠ 0) (inRange : 896 ≤ sumExp)
    (markerOrMask : sumExp ≤ 971 ∨ mask.toNat ≠ 0)
    (bounds : mask.toNat.log2 ≤ magnitude.toNat.log2 ∧
      magnitude.toNat.log2 ≤ mask.toNat.log2 + 1) :
    (graphicsNormalize magnitude mask sumExp).2.2 =
      min (sumExp - 896) (76 - magnitude.toNat.log2) := by
  let vec := graphicsLZAVector mask sumExp
  let shift := (graphicsLZA77 mask sumExp).toNat
  let e := magnitude.toNat.log2
  let j := mask.toNat.log2
  let cap := 972 - sumExp
  obtain ⟨nz, lead⟩ := graphicsLZAVector_info mask sumExp inRange markerOrMask
  have count := leadingZeroTree_rightPad (w := 77) (pad := 51) (depth := 7) (by decide) vec nz
  change shift + vec.toNat.log2 + 1 = 77 at count
  change vec.toNat.log2 = max j cap at lead
  rw [lead] at count
  have hm : e < 51 := (Nat.log2_lt nonzero).mpr magnitude.isLt
  have win : e + shift ≤ 77 := by
    have := Nat.le_max_left j cap
    change j ≤ e ∧ e ≤ j + 1 at bounds
    omega
  have correction := (graphicsNormalize_window magnitude shift nonzero win).2
  change (if (magnitude.setWidth 78 <<< shift).msb then shift - 1 else shift) =
    min (sumExp - 896) (76 - e)
  rw [correction]
  change (if decide (e + shift = 77) then shift - 1 else shift) = _
  simp only [decide_eq_true_eq]
  change j ≤ e ∧ e ≤ j + 1 at bounds
  split <;> omega

/-- **Source:** Russinoff, §22.4, Lemma 22.19, subtraction path.
**Statement:** The actual two-order mask of the subtraction operands gives the
proper exponent-limited normalization shift.
**Proof:** Combine the unknown-order mask bound with the proof of the exponent
marker and the one-bit correction.
**Formalization:** The magnitude must be nonzero, and the clamp supplies the
marker when the integer magnitude is one and the raw mask vanishes. -/
theorem graphicsNormalize_subtract (large small : BitVec 48) (distance sumExp : Nat)
    (largeNegative : Bool) (inRange : 896 ≤ sumExp) :
    let inputs := graphicsAlignedAddends large small distance true
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 true largeNegative inputs.2.2
    let mask := graphicsLZAMask inputs.1 inputs.2.1
    result.2.2 = false → result.1.toNat ≠ 0 → (result.1.toNat = 1 → sumExp ≤ 971) →
      (graphicsNormalize result.1 mask sumExp).2.2 =
        min (sumExp - 896) (76 - result.1.toNat.log2) := by
  intro inputs result mask nonsevere nz marker
  have bounds := graphicsLZAMask_subtract large small distance largeNegative nonsevere nz
  change (mask.toNat = 0 ∧ result.1.toNat = 1) ∨
    (mask.toNat ≠ 0 ∧ mask.toNat.log2 ≤ result.1.toNat.log2 ∧
      result.1.toNat.log2 ≤ mask.toNat.log2 + 1) at bounds
  apply graphicsNormalize_correct _ _ _ nz inRange
  · exact bounds.elim (fun h => Or.inl (marker h.2)) (fun h => Or.inr h.1)
  · rcases bounds with ⟨hz, hm⟩ | ⟨_, hh⟩
    · rw [hz, hm]
      decide
    · exact hh

private theorem graphicsLZAMask_bit (x y : BitVec 52) (i : Nat) (hi : i < 50) :
    let prop (n : Nat) := x.getLsbD n ^^ y.getLsbD n
    let kill (n : Nat) := !(x.getLsbD n || y.getLsbD n)
    let gen (n : Nat) := x.getLsbD n && y.getLsbD n
    (graphicsLZAMask x y).getLsbD i =
      !(((prop (i + 2) ^^ kill (i + 1)) && (prop (i + 1) ^^ kill i)) ||
        ((prop (i + 2) ^^ gen (i + 1)) && (prop (i + 1) ^^ gen i))) := by
  simp only [graphicsLZAMask, graphicsPredict, unorderedSumPredictor,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_not,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hi,
    show 1 + i < 51 by omega, show 1 + i < 52 by omega, show ¬ 1 + i < 1 by omega,
    decide_true, decide_false, Bool.not_false, Bool.true_and, Nat.add_sub_cancel_left]
  rw [show 1 + (1 + i) = i + 2 by omega, show 1 + i = i + 1 by omega]
  simp only [show i < 51 + 1 by omega, decide_true, Bool.true_and]

private theorem graphicsBiasedBit (low i : Nat) (hi : i < 51) :
    (2^51 + low).testBit i = low.testBit i := Nat.testBit_two_pow_add_gt hi low

private theorem graphicsBiasedBit_top (low : Nat) (hLow : low < 2^51) :
    (2^51 + low).testBit 51 = true := by
  rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hLow]
  decide

/-- **Source:** Russinoff, §22.4, Lemmas 22.8, 22.15 and 22.19, addition path.
**Statement:** For a nonzero aligned same-sign sum, the unknown-order source mask
is nonzero. Its highest set bit is the greater leading index of the two retained
coefficients and is at most one place below the sum's highest set bit.
**Proof:** The bias fixes bit 51 in both operands. For each position above the
highest occupied coefficient bit the continuation test holds in both words.
At the highest occupied bit at least one operand bit breaks the continuation.
**Formalization:** This branch proves the bound directly from the mask bits,
since the high input column generates a carry. -/
theorem graphicsLZAMask_add (large small : BitVec 48) (distance : Nat) (largeNegative : Bool) :
    let inputs := graphicsAlignedAddends large small distance false
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 false largeNegative inputs.2.2
    let mask := (graphicsLZAMask inputs.1 inputs.2.1).toNat
    result.1.toNat ≠ 0 →
      mask ≠ 0 ∧ mask.log2 ≤ result.1.toNat.log2 ∧ result.1.toNat.log2 ≤ mask.log2 + 1 := by
  intro inputs result mask nonzero
  let x := inputs.1
  let y := inputs.2.1
  let l := 4 * large.toNat
  let q := 4 * small.toNat / 2^distance
  obtain ⟨hx, hy, _⟩ := graphicsAlignedAddends_values large small distance false
  change x.toNat = 2^51 + q at hx
  change y.toNat = 2^51 + l at hy
  have mag := (graphicsAlignedMagnitude_values large small distance false largeNegative).1
  change result.1.toNat = l + q at mag
  have hl : l < 2^50 := by have := large.isLt; dsimp [l]; omega
  have hq : q < 2^50 := by
    have := small.isLt
    have := Nat.div_le_self (4 * small.toNat) (2^distance)
    dsimp [q]
    omega
  let j := (l ||| q).log2
  have nz : l ||| q ≠ 0 := by
    intro he
    obtain ⟨hz, hw⟩ := Nat.or_eq_zero_iff.mp he
    exact nonzero (by rw [mag, hz, hw])
  have jlt : j < 50 := (Nat.log2_lt nz).mpr (Nat.or_lt_two_pow hl hq)
  have clear (i : Nat) (hi : j < i) (lim : i < 51) :
      x.getLsbD i = false ∧ y.getLsbD i = false := by
    have lt : l ||| q < 2^i := (Nat.log2_lt nz).mp hi
    have absent := Nat.testBit_lt_two_pow lt
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at absent
    change x.toNat.testBit i = false ∧ y.toNat.testBit i = false
    rw [hx, hy, graphicsBiasedBit _ _ lim, graphicsBiasedBit _ _ lim]
    exact ⟨absent.2, absent.1⟩
  have propClear (i : Nat) (hi : j < i) (lim : i ≤ 51) :
      (x.getLsbD i ^^ y.getLsbD i) = false := by
    by_cases ht : i < 51
    · obtain ⟨a, b⟩ := clear i hi ht
      rw [a, b]
      decide
    · have eq : i = 51 := by omega
      change (x.toNat.testBit i ^^ y.toNat.testBit i) = false
      rw [eq, hx, hy, graphicsBiasedBit_top _ (Nat.lt_trans hq (by decide)),
        graphicsBiasedBit_top _ (Nat.lt_trans hl (by decide))]
      decide
  have leading : (x.getLsbD j || y.getLsbD j) = true := by
    change (x.toNat.testBit j || y.toNat.testBit j) = true
    rw [hx, hy, graphicsBiasedBit _ _ (by omega),
      graphicsBiasedBit _ _ (by omega), Bool.or_comm, ← Nat.testBit_or]
    exact Nat.testBit_log2 nz
  have bitJ : (graphicsLZAMask x y).getLsbD j = true := by
    rw [graphicsLZAMask_bit _ _ _ jlt]
    dsimp only
    rw [propClear (j + 2) (by omega) (by omega),
      propClear (j + 1) (by omega) (by omega), leading]
    obtain ⟨a, b⟩ := clear (j + 1) (by omega) (by omega)
    rw [a, b]
    rfl
  have lower : 2^j ≤ mask := Nat.ge_two_pow_of_testBit bitJ
  have maskNz : mask ≠ 0 := by have := Nat.two_pow_pos j; omega
  have clearMask (i : Nat) (hi : j + 1 ≤ i) : mask.testBit i = false := by
    have jlt_i : j < i := by omega
    change (graphicsLZAMask x y).getLsbD i = false
    by_cases ilt : i < 50
    · rw [graphicsLZAMask_bit _ _ _ ilt]
      dsimp only
      rw [propClear (i + 2) (by omega) (by omega),
        propClear (i + 1) (by omega) (by omega)]
      obtain ⟨a, b⟩ := clear i jlt_i (by omega)
      obtain ⟨c, d⟩ := clear (i + 1) (by omega) (by omega)
      rw [a, b, c, d]
      decide
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (graphicsLZAMask x y).isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))
  have upper : mask < 2^(j + 1) := by
    apply (Nat.log2_lt maskNz).mp
    by_cases h : mask.log2 < j + 1
    · exact h
    · exact False.elim (Bool.false_ne_true ((clearMask _ (by omega)).symm.trans (Nat.testBit_log2 maskNz)))
  have e : mask.log2 = j := (Nat.log2_eq_iff maskNz).mpr ⟨lower, upper⟩
  have lowBound : 2^j ≤ l + q :=
    Nat.le_trans (((Nat.log2_eq_iff nz).mp rfl).1) Nat.or_le_add
  have bothSmall : l < 2^(j + 1) ∧ q < 2^(j + 1) := by
    have b := ((Nat.log2_eq_iff nz).mp rfl).2
    have bound (a b : Nat) : a ≤ a ||| b := Nat.le_of_testBit (by intro i hi; simp [hi])
    refine ⟨Nat.lt_of_le_of_lt (bound l q) b, Nat.lt_of_le_of_lt ?_ b⟩
    rw [Nat.or_comm]
    exact bound ..
  have upperBound : l + q < 2^(j + 1 + 1) := by rw [Nat.pow_succ]; omega
  rw [mag] at nonzero ⊢
  refine ⟨maskNz, ?_, ?_⟩
  · rw [e]
    exact (Nat.le_log2 nonzero).mpr lowBound
  · rw [e]
    exact Nat.le_of_lt_succ ((Nat.log2_lt nonzero).mpr upperBound)

/-- **Source:** Russinoff, §22.4, Lemma 22.19, addition path.
**Statement:** The source mask computes the exponent-limited shift for any nonzero
integer magnitude produced by same-sign addition.
**Proof:** Apply the same-sign mask bound to the shared normalization theorem.
**Formalization:** The raw mask is nonzero in this branch. -/
theorem graphicsNormalize_add (large small : BitVec 48) (distance sumExp : Nat)
    (largeNegative : Bool) (inRange : 896 ≤ sumExp) :
    let inputs := graphicsAlignedAddends large small distance false
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 false largeNegative inputs.2.2
    let mask := graphicsLZAMask inputs.1 inputs.2.1
    result.1.toNat ≠ 0 →
      (graphicsNormalize result.1 mask sumExp).2.2 =
        min (sumExp - 896) (76 - result.1.toNat.log2) := by
  intro inputs result mask nz
  obtain ⟨maskNz, lower, upper⟩ := graphicsLZAMask_add large small distance largeNegative nz
  exact graphicsNormalize_correct result.1 mask sumExp nz inRange (.inr maskNz) ⟨lower, upper⟩

/-!
## Work through a cancellation

Use significands 12 and 9 at the same exponent with opposite signs.
The selected operand is positive. The two extra positions turn the
coefficients into 48 and 36, leaving magnitude 12 and sticky zero.
Its highest set bit is 3. At rebased exponent 970, the exponent clamp
permits 74 shifts, so the corrected shift is 73. At exponent 960 the
corrected shift is 64, leaving the result below the normal range.

```lean
import FormalArithmetic.Datapath.GraphicsAlignment
open FormalArithmetic.Datapath

def alignmentExample := graphicsAlignedAddends 12 9 0 true
def magnitudeExample := graphicsAlignedMagnitude alignmentExample.1 alignmentExample.2.1
  true false alignmentExample.2.2
def maskExample := graphicsLZAMask alignmentExample.1 alignmentExample.2.1
#eval magnitudeExample
#eval (graphicsNormalize magnitudeExample.1 maskExample 970).2.2
#eval (graphicsNormalize magnitudeExample.1 maskExample 960).2.2
```
-/


/-- **Source:** Russinoff, §22.4, Lemmas 22.11–22.12.
**Statement:** The signed fine-grid integer in the alignment proof decodes to the
scaled fused terms at their respective exponent weights.
**Proof:** Reposition the first coefficient by the exponent gap. Factor the shared
scale at the smaller exponent for either sign of the other coefficient.
**Formalization:** `largeExponent` and `smallExponent` are the adder's biased
exponents, and the sign of the selected first operand applies to the whole result.
The two low alignment positions account for the offset 304 instead of 302. -/
theorem graphicsAlignment_value (large small : BitVec 48) (sub largeNegative : Bool)
    (largeExponent smallExponent scale : Int) (ordered : smallExponent ≤ largeExponent) :
    let distance := (largeExponent - smallExponent).toNat
    let largeAligned := 4 * large.toNat * 2^distance
    let smallAligned := 4 * small.toNat
    let exact : Int := if sub then (largeAligned : Int) - smallAligned
      else ((largeAligned + smallAligned : Nat) : Int)
    let p := (large.toNat : Rat) * binaryScale (scale + largeExponent - 302)
    let c := (small.toNat : Rat) * binaryScale (scale + smallExponent - 302)
    (if largeNegative then -(exact : Rat) else (exact : Rat)) *
      binaryScale (scale + smallExponent - 304) =
        if largeNegative then -(if sub then p - c else p + c)
        else (if sub then p - c else p + c) := by
  let distance := (largeExponent - smallExponent).toNat
  let unit := scale + smallExponent - 304
  have two : (4 : Rat) = binaryScale 2 := by decide +kernel
  have dist : 2 + ((distance : Int) + unit) = scale + largeExponent - 302 := by
    dsimp [distance, unit]
    omega
  have one : 2 + unit = scale + smallExponent - 302 := by dsimp [unit]; omega
  have hi : ((4 * large.toNat * 2^distance : Nat) : Rat) * binaryScale unit =
      (large.toNat : Rat) * binaryScale (scale + largeExponent - 302) := by
    rw [Rat.natCast_mul, Rat.natCast_mul]
    change (4 * (large.toNat : Rat) * ((2^distance : Nat) : Rat)) * binaryScale unit = _
    have exp : ((2^distance : Nat) : Rat) = binaryScale (distance : Int) := by
      simp [binaryScale, Rat.zpow_natCast]
    rw [exp, two, Rat.mul_comm (binaryScale 2) (large.toNat : Rat),
      Rat.mul_assoc, Rat.mul_assoc, ← binaryScale_add, ← binaryScale_add, dist]
  have lo : ((4 * small.toNat : Nat) : Rat) * binaryScale unit =
      (small.toNat : Rat) * binaryScale (scale + smallExponent - 302) := by
    rw [Rat.natCast_mul]
    change 4 * (small.toNat : Rat) * binaryScale unit = _
    rw [two, Rat.mul_comm (binaryScale 2) (small.toNat : Rat), Rat.mul_assoc, ← binaryScale_add, one]
  change (if largeNegative then -((if sub then (↑(4 * large.toNat * 2^distance) : Int) -
      ↑(4 * small.toNat) else ↑(4 * large.toNat * 2^distance + 4 * small.toNat) : Int) : Rat)
    else ((if sub then (↑(4 * large.toNat * 2^distance) : Int) - ↑(4 * small.toNat)
      else ↑(4 * large.toNat * 2^distance + 4 * small.toNat) : Int) : Rat)) * binaryScale unit = _
  cases sub <;> cases largeNegative <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Rat.intCast_natCast, Rat.natCast_add,
      Rat.intCast_sub, Rat.sub_eq_add_neg, Rat.neg_mul, Rat.add_mul, hi, lo]

/-- **Source:** Russinoff, §22.4, Lemmas 22.19 and 22.23.
**Statement:** The widened shifted word retains the full magnitude times the
corrected shift weight, with another factor of two if the top bit is set.
**Proof:** The predictor bound keeps the highest shifted bit at or below 77.
The bit test can only subtract one when the initial shift is positive.
**Formalization:** The numerical equation accounts for both source slicing paths. -/
theorem graphicsNormalize_word (magnitude : BitVec 51) (mask : BitVec 50) (sumExp : Nat)
    (nonzero : magnitude.toNat ≠ 0) (inRange : 896 ≤ sumExp)
    (markerOrMask : sumExp ≤ 971 ∨ mask.toNat ≠ 0)
    (bounds : mask.toNat.log2 ≤ magnitude.toNat.log2 ∧
      magnitude.toNat.log2 ≤ mask.toNat.log2 + 1) :
    let normalized := graphicsNormalize magnitude mask sumExp
    normalized.1.toNat = magnitude.toNat * 2^(normalized.2.2 + normalized.2.1.toNat) := by
  let vec := graphicsLZAVector mask sumExp
  let shift := (graphicsLZA77 mask sumExp).toNat
  let e := magnitude.toNat.log2
  let j := mask.toNat.log2
  let cap := 972 - sumExp
  obtain ⟨nz, lead⟩ := graphicsLZAVector_info mask sumExp inRange markerOrMask
  have count := leadingZeroTree_rightPad (w := 77) (pad := 51) (depth := 7) (by decide) vec nz
  change shift + vec.toNat.log2 + 1 = 77 at count
  change vec.toNat.log2 = max j cap at lead
  rw [lead] at count
  have hm : e < 51 := (Nat.log2_lt nonzero).mpr magnitude.isLt
  have win : e + shift ≤ 77 := by
    have := Nat.le_max_left j cap
    change j ≤ e ∧ e ≤ j + 1 at bounds
    omega
  obtain ⟨value, correction⟩ := graphicsNormalize_window magnitude shift nonzero win
  let shifted := magnitude.setWidth 78 <<< shift
  change shifted.toNat = magnitude.toNat * 2^((if shifted.msb then shift - 1 else shift) + shifted.msb.toNat)
  rw [value, correction]
  change magnitude.toNat * 2^shift =
    magnitude.toNat * 2^((if decide (e + shift = 77) then shift - 1 else shift) + (decide (e + shift = 77)).toNat)
  by_cases over : e + shift = 77
  · rw [decide_eq_true over, ite_eq_left rfl, Bool.toNat_true,
      show shift - 1 + 1 = shift by omega]
  · rw [decide_eq_false over, ite_eq_right Bool.false_ne_true, Bool.toNat_false, Nat.add_zero]

end FormalArithmetic.Datapath
