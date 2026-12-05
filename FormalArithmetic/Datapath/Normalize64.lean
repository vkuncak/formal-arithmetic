import FormalArithmetic.Add.LeadingZero
import FormalArithmetic.Add.OrderedLZA
import FormalArithmetic.Add.Ripple

/-!
# Cancellation anticipation and normalization in double precision

A difference of one between two 107-bit integers may require a long
normalizing shift. Its length depends on the position of the first surviving
one, which ordinarily becomes known only after subtraction. On the exact
near path, the larger and smaller aligned magnitudes fit in 107 bits of
the 108-bit addition datapath. Subtract by complementing the smaller
word and inserting a carry-in of one. The low 108 bits are the difference.
The top carry records that the subtraction did not borrow.

In parallel with subtraction, the leading-zero anticipator places the
two magnitudes at bit 21 of separate 128-bit words and complements the
second. Section 17.4 applies the ordered predictor to those words.
The prediction's highest one may be a position above the exact
one. Shifting the prediction right once before counting gives the
leading-zero count of the padded difference or one more.

The smaller operand has already been aligned and magnitude order
established in this slice. The theorem applies when the difference
is positive. Equal magnitudes are handled by the cancellation result,
before normalization of a nonzero significand.
-/

namespace FormalArithmetic.Datapath

/-- **Source:** Russinoff, §17.3 and §17.4, exact near subtraction.
**Definition:** Form the 108-bit difference and its carry-out.
**Rationale:** Complementing the second input and adding an incoming one gives subtraction.
**Formalization:** The separate carry represents the 109th bit of the widened result. -/
def cancellationAdd64 (larger smaller : BitVec 108) : BitVec 108 × Bool :=
  Add.addCarry larger (~~~smaller) true

/-- **Source:** Russinoff, §17.3 and §17.4, exact near subtraction.
**Statement:** Ordered magnitudes give their exact difference and a set carry-out.
**Proof:** The 109-bit sum is one 108-bit period plus the difference.
**Formalization:** Interpret the input words and low result as unsigned naturals. -/
theorem cancellationAdd64_correct (larger smaller : BitVec 108)
    (ordered : smaller.toNat ≤ larger.toNat) :
    (cancellationAdd64 larger smaller).1.toNat = larger.toNat - smaller.toNat ∧
      (cancellationAdd64 larger smaller).2 = true := by
  let result := cancellationAdd64 larger smaller
  have exactSum := Add.addCarry_correct larger (~~~smaller) true
  change larger.toNat + (~~~smaller).toNat + 1 =
    result.1.toNat + 2 ^ 108 * result.2.toNat at exactSum
  rw [BitVec.toNat_not] at exactSum
  have smallerBound := smaller.isLt
  have resultBound := result.1.isLt
  change result.1.toNat = larger.toNat - smaller.toNat ∧ result.2 = true
  cases carry : result.2
  · simp only [carry, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at exactSum
    omega
  · simp only [carry, Bool.toNat_true, Nat.mul_one] at exactSum
    exact ⟨by omega, rfl⟩

private def lzaRegister64 (x : BitVec 108) : BitVec 128 :=
  x.extractLsb' 0 107 ++ 0#21

private theorem lzaRegister64_value (x : BitVec 108) (fit : x.toNat < 2 ^ 107) :
    (lzaRegister64 x).toNat = x.toNat * 2 ^ 21 := by
  simp [lzaRegister64, BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt fit, Nat.shiftLeft_eq]

/-- **Source:** Russinoff, §17.4, `LZA128` and Lemma 17.11.
**Definition:** Count leading zeros in the padded prediction for an ordered near difference.
**Rationale:** The one-bit right shift compensates for the possible one-column prediction error.
**Formalization:** The 128-bit leading-zero tree returns a count in seven bits. -/
def cancellationLZA64 (larger smaller : BitVec 108) : BitVec 7 :=
  let mark := Add.orderedSumPredictor (lzaRegister64 larger) (~~~(lzaRegister64 smaller))
  (Add.leadingZeroTree 7 (mark >>> 1)).2

private theorem log2_mul_twoPow (x n : Nat) (nonzero : x ≠ 0) :
    (x * 2 ^ n).log2 = x.log2 + n := by
  obtain ⟨lower, upper⟩ := (Nat.log2_eq_iff nonzero).mp rfl
  apply (Nat.log2_eq_iff (Nat.mul_ne_zero nonzero (Nat.ne_of_gt (Nat.two_pow_pos n)))).mpr
  constructor
  · rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ lower
  · rw [show x.log2 + n + 1 = (x.log2 + 1) + n by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right upper (Nat.two_pow_pos _)

private theorem log2_half (p : Nat) (wide : 2 ≤ p) : (p / 2).log2 + 1 = p.log2 := by
  obtain ⟨lower, upper⟩ := (Nat.log2_eq_iff (show p / 2 ≠ 0 by omega)).mp rfl
  apply ((Nat.log2_eq_iff (show p ≠ 0 by omega)).mpr ?_).symm
  constructor
  · rw [Nat.pow_succ]
    omega
  · rw [Nat.pow_succ]
    omega

/-- **Source:** Russinoff, §17.4, Lemma 17.11.
**Statement:** The anticipated count is positive, and adding it to the leading index
of the exact difference puts that index at 106 or 107.
**Proof:** Apply the ordered predictor bound after appending 21 low zeros.
Then account for the one-bit right shift and use the leading-zero tree invariant.
**Formalization:** Bound the larger aligned magnitude by 107 bits and require strict order. -/
theorem cancellationLZA64_correct (larger smaller : BitVec 108)
    (fit : larger.toNat < 2 ^ 107) (ordered : smaller.toNat < larger.toNat) :
    let lza := (cancellationLZA64 larger smaller).toNat
    let highest := (larger.toNat - smaller.toNat).log2
    0 < lza ∧ 106 ≤ lza + highest ∧ lza + highest ≤ 107 := by
  let u := lzaRegister64 larger
  let v := ~~~(lzaRegister64 smaller)
  let mark := Add.orderedSumPredictor u v
  let delta := larger.toNat - smaller.toNat
  have deltaPos : 0 < delta := by unfold delta; omega
  have total : u.toNat + v.toNat + 1 = 2 ^ 128 + delta * 2 ^ 21 := by
    have smallFit := Nat.lt_trans ordered fit
    have paddedBound := (lzaRegister64 smaller).isLt
    change (lzaRegister64 larger).toNat + (~~~(lzaRegister64 smaller)).toNat + 1 = _
    rw [lzaRegister64_value larger fit, BitVec.toNat_not, lzaRegister64_value smaller smallFit,
      Nat.mul_comm delta, Nat.mul_sub_left_distrib, Nat.mul_comm (2 ^ 21) smaller.toNat,
      Nat.mul_comm (2 ^ 21) larger.toNat]
    rw [lzaRegister64_value smaller smallFit] at paddedBound
    omega
  have shiftPos : 2 ≤ delta * 2 ^ 21 := by omega
  have above : 2 ^ 128 < u.toNat + v.toNat := by omega
  have nonempty : 0 < u.toNat + v.toNat - 2 ^ 128 := by omega
  obtain ⟨markBound, _, indexLower, indexUpper⟩ :=
    (Add.orderedSumPredictor_correct u v (Nat.le_of_lt above)).2 nonempty
  change 2 ≤ mark.toNat at markBound
  change mark.toNat.log2 - 1 ≤ (u.toNat + v.toNat - 2 ^ 128 + 1).log2 at indexLower
  change (u.toNat + v.toNat - 2 ^ 128 + 1).log2 ≤ mark.toNat.log2 at indexUpper
  have shiftedValue : u.toNat + v.toNat - 2 ^ 128 + 1 = delta * 2 ^ 21 := by omega
  rw [shiftedValue, log2_mul_twoPow delta 21 (by omega)] at indexLower indexUpper
  have halfValue : (mark >>> 1).toNat = mark.toNat / 2 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have count := (Add.leadingZeroTree_correct 7 (mark >>> 1)).2 (by rw [halfValue]; omega)
  rw [halfValue] at count
  have halfIndex := log2_half mark.toNat markBound
  have maxIndex := (Nat.log2_lt (show mark.toNat ≠ 0 by omega)).mpr mark.isLt
  change 0 < (Add.leadingZeroTree 7 (mark >>> 1)).2.toNat ∧
      106 ≤ (Add.leadingZeroTree 7 (mark >>> 1)).2.toNat + delta.log2 ∧
      (Add.leadingZeroTree 7 (mark >>> 1)).2.toNat + delta.log2 ≤ 107
  omega

/-!
## Clamp the left shift at the subnormal boundary

When the anticipated shift is less than the larger exponent field,
take the whole shift and subtract it from that exponent. Otherwise
the result's exponent field is zero and the shift stops at one
less than the original exponent. The stored exponent fields zero
and one share the same effective exponent, so this last unit must
be retained. No bits are lost in the shifted 108-bit significand.
-/

/-- **Source:** Russinoff, §17.5 and the outputs of `computeLshift`.
**Definition:** The shifted significand, actual left shift, and output exponent field.
**Rationale:** Rounding needs both the shifted word and the exponent adjustment.
**Formalization:** Store the exponent and shift as naturals. -/
structure NearNormalized64 where
  /-- The shifted absolute difference. -/
  significand : BitVec 108
  /-- The number of low positions introduced by the shift. -/
  shift : Nat
  /-- The exponent field before final rounding. -/
  exponent : Nat
  deriving Repr

/-- **Source:** Russinoff, §17.5, `computeLshift` on the near path.
**Definition:** Shift the 108-bit difference by the anticipated or capped amount.
**Rationale:** The clamp preserves the effective exponent at the subnormal boundary.
**Formalization:** Natural subtraction encodes the zero case of the cap. -/
def normalizeNear64 (larger smaller : BitVec 108) (exponent : Nat) : NearNormalized64 :=
  let lza := (cancellationLZA64 larger smaller).toNat
  let shift := if lza < exponent then lza else exponent - 1
  ⟨(cancellationAdd64 larger smaller).1 <<< shift, shift, exponent - lza⟩

/-- **Source:** Russinoff, §17.5, near-path cases of Lemmas 17.12–17.13.
**Statement:** The left shift loses no bits, locates the leading bit as required for rounding,
and preserves the effective scaling exponent.
**Proof:** The shift never exceeds the predicted count. The cap uses one
fewer bit of shift when the exponent field becomes zero.
**Formalization:** Coded exponent fields zero and one both have effective exponent one. -/
theorem normalizeNear64_correct (larger smaller : BitVec 108) (exponent : Nat)
    (fit : larger.toNat < 2 ^ 107) (ordered : smaller.toNat < larger.toNat) :
    let result := normalizeNear64 larger smaller exponent
    result.significand.toNat = (larger.toNat - smaller.toNat) * 2 ^ result.shift ∧
      (0 < result.exponent → 106 ≤ result.significand.toNat.log2) ∧
      (result.exponent = 0 → result.significand.toNat.log2 ≤ 106) ∧
      result.shift + max 1 result.exponent = max 1 exponent := by
  let lza := (cancellationLZA64 larger smaller).toNat
  let delta := larger.toNat - smaller.toNat
  let shift := if lza < exponent then lza else exponent - 1
  let result := normalizeNear64 larger smaller exponent
  have deltaNz : delta ≠ 0 := by unfold delta; omega
  have deltaSmall : delta.log2 < 107 := (Nat.log2_lt deltaNz).mpr (by unfold delta; omega)
  obtain ⟨lzaPos, lzaLower, lzaUpper⟩ := cancellationLZA64_correct larger smaller fit ordered
  change 0 < lza at lzaPos
  change 106 ≤ lza + delta.log2 at lzaLower
  change lza + delta.log2 ≤ 107 at lzaUpper
  have shiftBound : shift ≤ lza := by
    unfold shift
    split <;> omega
  have shiftedLog := log2_mul_twoPow delta shift deltaNz
  have shiftedNonzero := Nat.mul_ne_zero deltaNz (Nat.ne_of_gt (Nat.two_pow_pos shift))
  have shiftedFit : delta * 2 ^ shift < 2 ^ 108 :=
    (Nat.log2_lt shiftedNonzero).mp (by omega)
  have extended : result.significand.toNat = delta * 2 ^ shift := by
    change ((cancellationAdd64 larger smaller).1 <<< shift).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, (cancellationAdd64_correct larger smaller (by omega)).1]
    exact Nat.mod_eq_of_lt shiftedFit
  change result.significand.toNat = delta * 2 ^ shift ∧
    (0 < exponent - lza → 106 ≤ result.significand.toNat.log2) ∧
    (exponent - lza = 0 → result.significand.toNat.log2 ≤ 106) ∧
    shift + max 1 (exponent - lza) = max 1 exponent
  refine ⟨extended, ?_⟩
  have resultLog : result.significand.toNat.log2 = delta.log2 + shift :=
    (congrArg Nat.log2 extended).trans shiftedLog
  rw [resultLog]
  by_cases normal : lza < exponent
  · have fullShift : shift = lza := ite_eq_left normal
    rw [fullShift]
    omega
  · have cappedShift : shift = exponent - 1 := ite_eq_right normal
    rw [cappedShift]
    omega

/-- **Source:** Russinoff, §17.5, Lemma 17.13, preservation of the exact near-path value.
**Statement:** The shifted coefficient and exponent together retain the exact scaled difference.
**Proof:** Move the significand's shift into the adjusted exponent and apply its preservation law.
**Formalization:** The two sides use the same units, with the common binary64 bias factored out. -/
theorem normalizeNear64_value (larger smaller : BitVec 108) (exponent : Nat)
    (fit : larger.toNat < 2 ^ 107) (ordered : smaller.toNat < larger.toNat) :
    let result := normalizeNear64 larger smaller exponent
    result.significand.toNat * 2 ^ max 1 result.exponent =
      (larger.toNat - smaller.toNat) * 2 ^ max 1 exponent := by
  obtain ⟨shifted, _, _, scale⟩ := normalizeNear64_correct larger smaller exponent fit ordered
  dsimp only
  rw [shifted, Nat.mul_assoc, ← Nat.pow_add, scale]

/-!
For a difference of one at the low bit, use aligned magnitudes $2^{106}+1$
and $2^{106}$. Subtraction returns 1 with carry-out set. The anticipator
returns 107 in this case. With exponent field 200, the result is shifted
by all 107 places and the exponent becomes 93. With exponent field 3, the
shift is capped at 2 and the output is one of the small coefficients
on exponent field 0's grid.

```lean
import FormalArithmetic.Datapath.Normalize64
open FormalArithmetic.Datapath

def largerMagnitude : BitVec 108 := BitVec.ofNat 108 (2 ^ 106 + 1)
def smallerMagnitude : BitVec 108 := BitVec.ofNat 108 (2 ^ 106)
#eval cancellationAdd64 largerMagnitude smallerMagnitude
#eval (cancellationLZA64 largerMagnitude smallerMagnitude).toNat
#eval normalizeNear64 largerMagnitude smallerMagnitude 200
#eval normalizeNear64 largerMagnitude smallerMagnitude 3
```
-/

end FormalArithmetic.Datapath
