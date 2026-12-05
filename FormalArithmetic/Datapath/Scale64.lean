import FormalArithmetic.Datapath.Multiply64

/-!
# Signed exponent control for binary64 FSCALE

FSCALE shares the multiplier but fixes its second significand to 1.
Consequently the stored scale operand only changes the binary weight of the
first coefficient. The scale is a signed 64-bit integer, so classify extreme
shifts before narrowing it. A shift of 4096 or more takes the large positive
path. A shift less than -4096 takes the large negative path. The ordinary
path adds a biased exponent to the suitably narrowed shift in 14 bits.

The effective biased exponent is one for a subnormal. For example, start
with the smallest positive subnormal, whose integer coefficient is one
and whose low bit weighs $2^{-1074}$. Scaling by one doubles that value
without changing the coefficient, so it remains subnormal. Conversely, the
unit significand of a normal operand is already restored before scaling.

On the right-shift path, subtract the biased exponent of the exact product
from one to get the requested shift. The datapath can cap the distance at
63. For FSCALE the numerical coefficient has at most 53 bits, so any
distance of 54 or more leaves a zero retained field and zero guard bit.
The sticky bit still records whether the original coefficient was nonzero.
This is why a large negative scale must retain the discarded-bit history
even if the retained magnitude is zero.
-/

namespace FormalArithmetic.Datapath.Scale64

open FormalArithmetic.Float

/-- **Source:** Russinoff §§16.1 and 16.3, Lemma 16.3.
**Definition:** The exponent circuit has separate routes for the two extreme
scale ranges and for the signed 14-bit sum.
**Rationale:** Classify the 64-bit operand before narrowing it.
**Formalization:** The ordinary case carries the complete internal exponent word. -/
inductive Control where
  | hugeNegative
  | ordinary (biased : BitVec 14)
  | hugePositive
  deriving DecidableEq, Repr

/-- **Source:** Russinoff §16.1, effective unbiased exponents.
**Definition:** The exponent field adjusted so that zero stands for effective biased exponent one.
**Rationale:** Normal and subnormal mantissas use the same low-bit weight at the format boundary.
**Formalization:** The unsigned field is compared before the integer addition. -/
def effectiveBias (field : BitVec 11) : Nat := max 1 field.toNat

/-- **Source:** Russinoff §16.3, Lemma 16.3.
**Definition:** Compare the signed scale to the two range limits and sum the
operands only in the ordinary case.
**Rationale:** A huge shift can discard the 14-bit exponent sum.
**Formalization:** The addition itself is modular on 14-bit words. -/
def exponentControl (field : BitVec 11) (scale : BitVec 64) : Control :=
  if scale.slt (BitVec.ofInt 64 (-4096)) then .hugeNegative
  else if (BitVec.ofInt 64 4096).sle scale then .hugePositive
  else .ordinary (BitVec.ofNat 14 (effectiveBias field) + scale.signExtend 14)

/-- **Source:** Russinoff §16.3, definition of hugeNegScale.
**Statement:** The lower route is selected precisely for signed scales strictly below -4096.
**Proof:** Decode the signed 64-bit comparison and split the control result.
**Formalization:** The boundary at -4096 is in range. -/
theorem exponentControl_negative (field : BitVec 11) (scale : BitVec 64) :
    exponentControl field scale = .hugeNegative ↔ scale.toInt < -4096 := by
  have low : (BitVec.ofInt 64 (-4096)).toInt = -4096 := by decide +kernel
  simp only [exponentControl, BitVec.slt_eq_decide, low, decide_eq_true_eq]
  split <;> simp_all
  split <;> simp_all

/-- **Source:** Russinoff §16.3, definition of hugePosScale.
**Statement:** The upper route is selected precisely for signed scales at least 4096.
**Proof:** Decode both signed comparisons and use the disjoint input ranges.
**Formalization:** The boundary at positive 4096 already takes the huge route. -/
theorem exponentControl_positive (field : BitVec 11) (scale : BitVec 64) :
    exponentControl field scale = .hugePositive ↔ 4096 ≤ scale.toInt := by
  have low : (BitVec.ofInt 64 (-4096)).toInt = -4096 := by decide +kernel
  have high : (BitVec.ofInt 64 4096).toInt = 4096 := by decide +kernel
  simp only [exponentControl, BitVec.slt_eq_decide, BitVec.sle_eq_decide, low, high, decide_eq_true_eq]
  split
  · simp_all
    omega
  · split <;> simp_all

private theorem effectiveBias_width (field : BitVec 11) :
    1 ≤ (effectiveBias field : Int) ∧ (effectiveBias field : Int) < 2048 := by
  have h := field.isLt
  change field.toNat < 2048 at h
  unfold effectiveBias
  omega

/-- **Source:** Russinoff §16.3, Lemma 16.3.
**Statement:** The ordinary word exponent is the exact signed sum and lies
strictly between -4096 and 6144.
**Proof:** Use the width bounds for the input field and scale to remove both balanced moduli.
**Formalization:** The statement permits all exponent-field patterns and assumes
that the scale passed the two range comparisons. -/
theorem exponentControl_ordinary (field : BitVec 11) (scale : BitVec 64)
    (lo : -4096 ≤ scale.toInt) (hi : scale.toInt < 4096) :
    ∃ biased : BitVec 14, exponentControl field scale = .ordinary biased ∧
      biased.toInt = (effectiveBias field : Int) + scale.toInt ∧
      -4096 < biased.toInt ∧ biased.toInt < 6144 := by
  obtain ⟨fieldLo, fieldHi⟩ := effectiveBias_width field
  have lowFalse : ¬scale.toInt < -4096 := by omega
  have highFalse : ¬4096 ≤ scale.toInt := by omega
  let bias := BitVec.ofNat 14 (effectiveBias field)
  let delta := scale.signExtend 14
  have biasValue : bias.toInt = (effectiveBias field : Int) := by
    rw [BitVec.toInt_ofNat']
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have deltaValue : delta.toInt = scale.toInt := by
    rw [BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ (by decide)]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have sum : (bias + delta).toInt = (effectiveBias field : Int) + scale.toInt := by
    rw [BitVec.toInt_add, biasValue, deltaValue]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  refine ⟨bias + delta, ?_, sum, ?_, ?_⟩
  · simp [exponentControl, BitVec.slt_eq_decide, BitVec.sle_eq_decide,
      lowFalse, highFalse, bias, delta]
  · omega
  · omega

/-- **Source:** Russinoff §§16.1 and 16.3, Corollary 16.4.
**Definition:** Shift the low-bit weight and keep the original finite coefficient and sign.
**Rationale:** Scaling is multiplication by a power of two.
**Formalization:** The argument is the signed 64-bit shift decoded as an integer. -/
def adjustWeight (x : Finite64) (shift : Int) : Finite64 :=
  {x with exponent := x.exponent + shift}

/-- **Source:** Russinoff §§16.1 and 16.3, Corollary 16.4.
**Statement:** Changing the low-bit weight gives the exact scaled rational.
**Proof:** Split the power of two at the sum of the exponents.
**Formalization:** The same identity holds for normal, subnormal and zero coefficients. -/
theorem adjustWeight_correct (x : Finite64) (shift : Int) :
    (adjustWeight x shift).value = x.value * binaryScale shift := by
  simp only [adjustWeight, Finite64.value, binaryScale_add, Rat.mul_assoc] <;> rfl

/-- **Source:** Russinoff §§16.1 and 16.3.
**Statement:** The finite handoff scales the value of the unpacked operand
by the signed shift.
**Proof:** Compose the exact finite decoder and the weight identity.
**Formalization:** The original sign is retained independently of the scaled value. -/
theorem adjustWeight_decoded (fields : Fields doubleFormat) (x : Finite64)
    (h : finite64 fields = some x) (shift : BitVec 64) :
    decodeFinite fields = some (x.sign, x.value) ∧
      (adjustWeight x shift.toInt).value = x.value * binaryScale shift.toInt :=
  ⟨finite64_sound fields x h, adjustWeight_correct x shift.toInt⟩

/-- **Source:** Russinoff §16.5, Theorem 16.2.
**Definition:** Use the decoded ordinary exponent from the 14-bit stage in
the Arm pack-and-round path.
**Rationale:** The signed scale is recovered by subtracting the original effective biased exponent.
**Formalization:** The outer option selects the ordinary-control route and the inner
option is the architectural reference result. -/
def scaleOrdinary (status : BitVec 32) (operand scale : BitVec 64) :
    Option (Option (ISA.Arm.Result doubleFormat)) :=
  let field := (unpackFields (f := doubleFormat) operand).exponent
  match exponentControl field scale with
  | .ordinary biased =>
    some (ISA.Arm.scale .double status operand (biased.toInt - (effectiveBias field : Int)))
  | _ => none

/-- **Source:** Russinoff §16.5, Theorem 16.2, ordinary exponent path.
**Statement:** The ordinary word-width exponent route gives the same architectural
result and exception status as scaling with the complete signed exponent.
**Proof:** Cancel the input exponent in the exact word sum.
**Formalization:** Special operand handling and final rounding use the common Arm reference. -/
theorem scaleOrdinary_correct (status : BitVec 32) (operand scale : BitVec 64)
    (lo : -4096 ≤ scale.toInt) (hi : scale.toInt < 4096) :
    scaleOrdinary status operand scale =
      some (ISA.Arm.scale .double status operand scale.toInt) := by
  unfold scaleOrdinary
  dsimp only
  obtain ⟨biased, eq, sum, _, _⟩ :=
    exponentControl_ordinary (unpackFields (f := doubleFormat) operand).exponent scale lo hi
  rw [eq]
  dsimp only
  rw [sum]
  congr 2
  omega

/-- **Source:** Russinoff §§16.3 and 16.5, right shift and Lemma 16.10.
**Definition:** The retained coefficient, next discarded bit, and OR of all lower discarded bits.
**Rationale:** These three components are enough to round after shifting the unsigned FSCALE coefficient.
**Formalization:** The guard and sticky fields describe the 53-bit coefficient after removing the
common factor supplied by the unit significand. -/
def cut (coefficient : BitVec 53) (distance : Nat) : Nat × Bool × Bool :=
  ( (coefficient >>> distance).toNat,
    distance != 0 && (coefficient >>> (distance-1)).toNat % 2 == 1,
    coefficient.toNat % 2^(distance-1) != 0 )

private theorem cut_far (coefficient : BitVec 53) (distance : Nat) (far : 54 ≤ distance) :
    cut coefficient distance = (0, false, coefficient.toNat != 0) := by
  have bound : coefficient.toNat < 2^53 := coefficient.isLt
  have guardBound : coefficient.toNat < 2^(distance-1) :=
    Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have outputBound : coefficient.toNat < 2^distance :=
    Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  simp [cut, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt guardBound,
    Nat.div_eq_of_lt outputBound, Nat.mod_eq_of_lt guardBound]

/-- **Source:** Russinoff §§16.3 and 16.5, right shift and Lemma 16.10.
**Statement:** Saturating the right shift at 63 preserves its retained coefficient, guard,
and sticky values for every binary64 FSCALE coefficient.
**Proof:** The ordinary distance is unchanged. On the saturated path both cuts lie
past the coefficient and retain only its nonzero information.
**Formalization:** The theorem holds even when the original distance exceeds the word size. -/
theorem cut_clamp (coefficient : BitVec 53) (distance : Nat) :
    cut coefficient (min 63 distance) = cut coefficient distance := by
  by_cases h : distance ≤ 63
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by omega), cut_far coefficient 63 (by decide), cut_far coefficient distance (by omega)]

/-!
## Saturating the exponent control

How many bits of a signed 64-bit scale can affect the answer? The input
format itself limits the useful range. A nonzero binary64 value shifted by
$4096$ already overflows, and one shifted by $-4096$ has lost every
magnitude bit on the result grid. Larger shifts in the same direction
take the same rounding paths. The extreme controls therefore use these two
representatives. The sign, rounding mode and, on the tiny path, the sticky
bit still distinguish the final words and status flags.
-/

/-- **Source:** Russinoff §§16.3 and 16.5, ordinary and extreme scale paths.
**Definition:** A binary64 scaling path using the signed exponent control.
**Rationale:** Only the ordinary path needs the exact signed 14-bit sum.
**Formalization:** The extreme paths use bounded representatives for the common Arm rounder. -/
def scale64 (status : BitVec 32) (operand shift : BitVec 64) :
    Option (ISA.Arm.Result doubleFormat) :=
  let field := (unpackFields (f := doubleFormat) operand).exponent
  match exponentControl field shift with
  | .hugeNegative => ISA.Arm.scale .double status operand (-4096)
  | .hugePositive => ISA.Arm.scale .double status operand 4096
  | .ordinary biased =>
    ISA.Arm.scale .double status operand (biased.toInt - (effectiveBias field : Int))

/-- **Source:** Russinoff Theorem 16.2, encoded FSCALE data and flags.
**Statement:** The bounded scale control gives the architectural data and FPSCR
for every operand and signed 64-bit scale.
**Proof:** The ordinary path cancels its bias exactly. The extreme paths use
the proven rounding invariance beyond either bound.
**Formalization:** Applies to special operands, both signs, and all FPSCR controls. -/
theorem scale64_correct (status : BitVec 32) (operand shift : BitVec 64) :
    scale64 status operand shift = ISA.Arm.scale .double status operand shift.toInt := by
  let field : BitVec 11 := (unpackFields (f := doubleFormat) operand).exponent
  change (match exponentControl field shift with
    | .hugeNegative => ISA.Arm.scale .double status operand (-4096)
    | .hugePositive => ISA.Arm.scale .double status operand 4096
    | .ordinary biased =>
      ISA.Arm.scale .double status operand (biased.toInt - (effectiveBias field : Int))) = _
  have clamp := ISA.Arm.scale_clamped_double status operand shift.toInt
  by_cases lo : shift.toInt < -4096
  · rw [(exponentControl_negative _ _).mpr lo]
    simpa only [lo,ite_true] using clamp
  · by_cases hi : 4096 ≤ shift.toInt
    · rw [(exponentControl_positive _ _).mpr hi]
      simpa only [lo,hi,ite_false,ite_true] using clamp
    · obtain ⟨biased,eq,weight,_,_⟩ := exponentControl_ordinary
        field shift (by omega) (by omega)
      rw [eq]
      dsimp only
      rw [weight]
      congr 1
      omega

end FormalArithmetic.Datapath.Scale64
