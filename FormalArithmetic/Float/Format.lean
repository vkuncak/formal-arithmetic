import FormalArithmetic.Float.Normalization
import Init.Data.BitVec.Lemmas
import Init.Data.Rat.Lemmas
import Init.Omega

/-!
# Floating-point fields and encodings

A format has a precision $p$ and an exponent width $q$. The stored
significand contains $p$ bits in an explicit format and $p-1$ bits
in an implicit format. The highest bit of the encoding is its sign.

The exponent field determines the scale. At exponent field zero,
the stored significand represents a multiple of $2^{2-p-B}$, where
$B=2^{q-1}-1$ is the exponent bias. In the middle of the exponent
range the leading significand bit is one, and the value is a
multiple of $2^{E-B+1-p}$. The largest exponent field encodes
infinities and NaNs. An explicit zero integer bit at a nonzero
exponent is unsupported, including at the largest exponent field.
-/

namespace FormalArithmetic.Float

/-- **Source:** Russinoff, §5.1, Def. 5.1.
**Definition:** A format specifies the presence of an integer bit, the precision, and the exponent width.
**Rationale:** Precision controls the spacing and exponent width controls the range.
**Formalization:** The two width constraints are carried by the format. -/
structure Format where
  explicit : Bool
  precision : Nat
  exponentWidth : Nat
  precision_ge : 2 ≤ precision
  exponentWidth_ge : 2 ≤ exponentWidth

/-- **Source:** Russinoff, §5.1, Def. 5.1.
**Definition:** The number of significand bits stored in the encoding.
**Rationale:** An implicit format omits the integer bit.
**Formalization:** The formula gives a positive natural number for either format. -/
def Format.significandWidth (f : Format) : Nat :=
  if f.explicit then f.precision else f.precision - 1

/-- **Source:** Russinoff, §5.1, Def. 5.2.
**Definition:** The total width of a format's encoding.
**Rationale:** Add the widths of all three fields.
**Formalization:** The final bit is the sign. -/
def Format.width (f : Format) : Nat := f.exponentWidth + f.significandWidth + 1

/-- **Source:** Russinoff, §5.1, Def. 5.4.
**Definition:** The three disjoint fields of an encoded word.
**Rationale:** Extract them once before interpreting the exponent and integer bit.
**Formalization:** Each vector has its field width in its type. -/
structure Fields (f : Format) where
  negative : Bool
  exponent : BitVec f.exponentWidth
  significand : BitVec f.significandWidth

/-- **Source:** Russinoff, §5.1, Fig. 5.1–5.2.
**Definition:** Assemble the sign, exponent, and significand into one word.
**Rationale:** The sign is above the exponent, which is above the significand.
**Formalization:** Word concatenation enforces field width. -/
def packFields {f : Format} (fields : Fields f) : BitVec f.width :=
  BitVec.cons fields.negative (fields.exponent ++ fields.significand)

/-- **Source:** Russinoff, §5.1, Def. 5.4.
**Definition:** Recover the sign, exponent, and significand fields.
**Rationale:** They are nonoverlapping slices of the word.
**Formalization:** Remove the sign before splitting the lower word. -/
def unpackFields {f : Format} (word : BitVec f.width) : Fields f :=
  let body := word.setWidth (f.exponentWidth + f.significandWidth)
  ⟨word.msb, body.extractLsb' f.significandWidth f.exponentWidth, body.setWidth f.significandWidth⟩

/-- **Source:** Russinoff, §5.1, Def. 5.4.
**Statement:** Unpacking assembled fields gives back all three inputs.
**Proof:** The leading bit is the sign and each remaining slice selects one operand of the concatenation.
**Formalization:** The equality includes signed zero and arbitrary special encodings. -/
theorem unpack_pack {f : Format} (fields : Fields f) :
    unpackFields (packFields fields) = fields := by
  obtain ⟨negative, exponent, significand⟩ := fields
  change Fields.mk (BitVec.cons negative (exponent ++ significand)).msb
    (((BitVec.cons negative (exponent ++ significand)).setWidth
      (f.exponentWidth + f.significandWidth)).extractLsb' f.significandWidth f.exponentWidth)
    (((BitVec.cons negative (exponent ++ significand)).setWidth
      (f.exponentWidth + f.significandWidth)).setWidth f.significandWidth) = _
  simp [BitVec.extractLsb'_append_eq_left, BitVec.setWidth_append_eq_right]

/-- **Source:** Russinoff, §5.1, Def. 5.4.
**Statement:** Every encoding is recovered by assembling its fields.
**Proof:** Concatenate the two slices and restore the head bit.
**Formalization:** Use the bundled inverse law for complementary low slices. -/
theorem pack_unpack {f : Format} (word : BitVec f.width) :
    packFields (unpackFields word) = word := by
  change BitVec (f.exponentWidth + f.significandWidth + 1) at word
  let body := word.setWidth (f.exponentWidth + f.significandWidth)
  change BitVec.cons word.msb
    (body.extractLsb' f.significandWidth f.exponentWidth ++ body.setWidth f.significandWidth) = word
  rw [BitVec.setWidth_eq_extractLsb' (Nat.le_add_left ..), BitVec.extractLsb'_append_extractLsb']
  rw [BitVec.msb_eq_getLsbD_last, show f.exponentWidth + f.significandWidth + 1 - 1 =
    f.exponentWidth + f.significandWidth by omega]
  simpa only [BitVec.setWidth_eq] using
    (BitVec.setWidth_succ (i := f.exponentWidth + f.significandWidth) word).symm

/-- **Source:** Russinoff, §§5.2–5.4, Defs. 5.5, 5.6, 5.13 and 5.20.
**Definition:** The eight disjoint kinds of floating-point encodings.
**Rationale:** Separate unsupported encodings from infinity and NaNs and retain pseudo-denormals before canonicalization.
**Formalization:** The sign remains in the fields, so positive and negative zero have the same class. -/
inductive EncodingClass where
  | zero | denormal | pseudoDenormal | normal | infinity | signalingNaN | quietNaN | unsupported
  deriving DecidableEq, Repr

private def mantissa {f : Format} (fields : Fields f) : BitVec (f.precision - 1) :=
  fields.significand.setWidth (f.precision - 1)

private def explicitBit {f : Format} (fields : Fields f) : Bool :=
  fields.significand.getLsbD (f.precision - 1)

private def maxExponent (f : Format) : BitVec f.exponentWidth :=
  BitVec.allOnes f.exponentWidth

/-- **Source:** Russinoff, §§5.2–5.4.
**Definition:** Classify one encoding using its exponent, integer bit and mantissa.
**Rationale:** First classify exponent-zero encodings and recognize unsupported explicit words. Then classify numeric normals and exponent-all-ones words.
**Formalization:** The integer bit controls classification only in an explicit format. -/
def classify {f : Format} (fields : Fields f) : EncodingClass :=
  if fields.exponent = 0 then
    if f.explicit && explicitBit fields then .pseudoDenormal
    else if fields.significand = 0 then .zero
    else .denormal
  else if f.explicit && !explicitBit fields then .unsupported
  else if fields.exponent = maxExponent f then
    if mantissa fields = 0 then .infinity
    else if (mantissa fields).msb then .quietNaN
    else .signalingNaN
  else .normal

/-- **Source:** Russinoff, §5.2, Def. 5.6.
**Statement:** An encoding is unsupported exactly when it is explicit, its exponent is nonzero, and its integer bit is zero.
**Proof:** Partition the exponent into zero, maximal and interior cases.
**Formalization:** The unsigned bit-vector field itself is compared with zero. -/
theorem classify_unsupported {f : Format} (fields : Fields f) :
    classify fields = .unsupported ↔
      f.explicit = true ∧ fields.exponent ≠ 0 ∧ explicitBit fields = false := by
  cases he : f.explicit <;> cases hi : explicitBit fields <;>
    simp only [classify, he, hi, Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, reduceIte, false_and, true_and, iff_false] <;>
    repeat' first | split | simp_all

/-- **Source:** Russinoff, §5.2, Def. 5.7.
**Definition:** The offset subtracted from the exponent field of a normal.
**Rationale:** The bias centers the representable normal exponents around zero.
**Formalization:** Use ordinary natural powers at the format's exponent width. -/
def Format.bias (f : Format) : Nat := 2 ^ (f.exponentWidth - 1) - 1

private def signedValue (negative : Bool) (magnitude : Rat) : Rat :=
  if negative then -magnitude else magnitude

private def wideMantissa {f : Format} (fields : Fields f) : Nat :=
  2 ^ (f.precision - 1) + (mantissa fields).toNat

private def normalValue {f : Format} (fields : Fields f) : Rat :=
  signedValue fields.negative ((wideMantissa fields : Rat) *
    (2 : Rat) ^ ((fields.exponent.toNat : Int) - f.bias + 1 - f.precision))

private def subnormalValue {f : Format} (fields : Fields f) : Rat :=
  signedValue fields.negative ((fields.significand.toNat : Rat) *
    (2 : Rat) ^ ((2 : Int) - f.precision - f.bias))

/-- **Source:** Russinoff, §§5.2–5.3, Defs. 5.8, 5.15 and 5.16.
**Definition:** Decode a supported finite value together with its sign.
**Rationale:** Keeping the sign separately distinguishes negative zero when the exact rational value is zero.
**Formalization:** Infinity, NaNs and unsupported words use the separate `classify` result and have no finite value. -/
def decodeFinite {f : Format} (fields : Fields f) : Option (Bool × Rat) :=
  match classify fields with
  | .zero => some (fields.negative, 0)
  | .normal => some (fields.negative, normalValue fields)
  | .pseudoDenormal | .denormal => some (fields.negative, subnormalValue fields)
  | _ => none

/-- **Source:** Russinoff, §5.3, Def. 5.14.
**Definition:** Encode either sign of zero.
**Rationale:** Exponent and significand are both zero.
**Formalization:** Build the fields directly with the given sign. -/
def zeroFields (f : Format) (negative : Bool) : Fields f := ⟨negative, 0, 0⟩

/-- **Source:** Russinoff, §5.3, Defs. 5.13–5.15.
**Statement:** The zero encoder and finite decoder preserve the requested zero sign.
**Proof:** All magnitude fields are zero, including the explicit bit if present.
**Formalization:** This holds for both explicit and implicit formats. -/
theorem decode_zero (f : Format) (negative : Bool) :
    decodeFinite (zeroFields f negative) = some (negative, 0) := by
  simp [decodeFinite, classify, zeroFields, explicitBit]

/-- **Source:** Russinoff, §5.3, discussion after Def. 5.16.
**Definition:** Convert a pseudo-denormal to the corresponding normal.
**Rationale:** Both represent the same exact value. Set only the exponent field to one.
**Formalization:** All other classes use their original fields. -/
def canonicalize {f : Format} (fields : Fields f) : Fields f :=
  if classify fields = .pseudoDenormal then {fields with exponent := 1}
  else fields

private theorem classify_pseudo {f : Format} (fields : Fields f) :
    classify fields = .pseudoDenormal ↔
      fields.exponent = 0 ∧ f.explicit = true ∧ explicitBit fields = true := by
  cases he : f.explicit <;> cases hi : explicitBit fields <;>
    simp only [classify, he, hi, Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, reduceIte, and_false, and_true, iff_false] <;>
    repeat' first | split | simp_all

private theorem explicit_significand {f : Format} (fields : Fields f)
    (he : f.explicit = true) (hb : explicitBit fields = true) :
    fields.significand.toNat = wideMantissa fields := by
  have hw : f.significandWidth = f.precision := by simp [Format.significandWidth, he]
  have hp := f.precision_ge
  have hs : f.significandWidth = (f.precision - 1) + 1 := by omega
  have h := congrArg BitVec.toNat (BitVec.setWidth_succ (i := f.precision - 1) fields.significand)
  rw [BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_cons'] at h
  unfold explicitBit at hb
  simpa [hb, Nat.shiftLeft_eq, wideMantissa, mantissa] using h

private theorem exponent_one {f : Format} :
    (1 : BitVec f.exponentWidth).toNat = 1 := by
  have h := f.exponentWidth_ge
  apply BitVec.toNat_one
  omega

private theorem one_ne_max (f : Format) : (1 : BitVec f.exponentWidth) ≠ maxExponent f := by
  intro he
  have hn := congrArg BitVec.toNat he
  have hl : 2 ^ 2 ≤ 2 ^ f.exponentWidth := Nat.pow_le_pow_right (by decide) f.exponentWidth_ge
  rw [exponent_one, maxExponent, BitVec.toNat_allOnes] at hn
  omega

private theorem pseudo_to_normal {f : Format} (fields : Fields f)
    (hc : classify fields = .pseudoDenormal) :
    classify (canonicalize fields) = .normal := by
  obtain ⟨_, he, hb⟩ := (classify_pseudo fields).mp hc
  have hWidth : f.exponentWidth ≠ 0 := by have := f.exponentWidth_ge; omega
  rw [canonicalize, ite_eq_left hc]
  simp [classify, explicitBit, he, hWidth, show
    fields.significand.getLsbD (f.precision - 1) = true from hb,
    show (1#f.exponentWidth) ≠ maxExponent f from one_ne_max f]

/-- **Source:** Russinoff, §5.3, discussion after Def. 5.16.
**Statement:** Canonicalization preserves the finite value and sign.
**Proof:** For a pseudo-denormal, the leading bit contributes $2^{p-1}$ to the mantissa and exponent field one uses the same scale as the denormal grid.
**Formalization:** The equality is on optional signed rational values and holds for any input encoding. -/
theorem decode_canonicalize {f : Format} (fields : Fields f) :
    decodeFinite (canonicalize fields) = decodeFinite fields := by
  by_cases hc : classify fields = .pseudoDenormal
  · obtain ⟨_, he, hb⟩ := (classify_pseudo fields).mp hc
    have hClass := pseudo_to_normal fields hc
    have hMagnitude := explicit_significand fields he hb
    simp only [decodeFinite, hc, hClass, normalValue, subnormalValue]
    rw [canonicalize, ite_eq_left hc]
    simp only [exponent_one, Int.ofNat_one]
    rw [hMagnitude, show ((1 : Int) - f.bias + 1 - f.precision) =
      (2 : Int) - f.precision - f.bias by omega]
    rfl
  · simp [canonicalize, hc]

/-- **Source:** Russinoff, §5.3, discussion after Def. 5.16.
**Statement:** The canonical encoding has no pseudo-denormal alias, and a second pass leaves it unchanged.
**Proof:** A changed exponent field is one and has the normal class.
**Formalization:** Idempotence applies to all classes. -/
theorem canonicalize_idempotent {f : Format} (fields : Fields f) :
    canonicalize (canonicalize fields) = canonicalize fields := by
  by_cases hc : classify fields = .pseudoDenormal
  · have hClass := pseudo_to_normal fields hc
    exact ite_eq_right (by simp [hClass])
  · simp [canonicalize, hc]

/-- **Source:** Russinoff, §5.4, Def. 5.22.
**Definition:** Set the quiet bit of an encoding.
**Rationale:** A signaling NaN becomes a quiet NaN with the other payload bits intact.
**Formalization:** Apply the bit mask to the original word. -/
def quietNaN {f : Format} (word : BitVec f.width) : BitVec f.width :=
  word ||| BitVec.twoPow f.width (f.precision - 2)

/-- **Source:** Russinoff, §5.4, Def. 5.22.
**Statement:** Quieting sets the quiet bit and preserves every other bit.
**Proof:** A one-bit mask has a single one at the selected index.
**Formalization:** Out-of-range queries still return the original zero bit. -/
theorem quietNaN_bit {f : Format} (word : BitVec f.width) (i : Nat) :
    (quietNaN word).getLsbD i = if i = f.precision - 2 then true else word.getLsbD i := by
  have q := f.precision_ge
  have hi : f.precision - 2 < f.width := by
    simp only [Format.width, Format.significandWidth]
    split <;> omega
  simp only [quietNaN, BitVec.getLsbD_or, BitVec.getLsbD_twoPow, hi, decide_true, Bool.true_and]
  split <;> simp_all [eq_comm]

/-- **Source:** Russinoff, §5.1, Def. 5.3.
**Definition:** The 16-bit half-precision interchange format.
**Rationale:** An implicit integer bit leaves ten fraction bits.
**Formalization:** The exponent field has five bits. -/
def halfFormat : Format := ⟨false, 11, 5, by decide, by decide⟩

/-- **Source:** Russinoff, §5.1, Def. 5.3.
**Definition:** The 32-bit single-precision interchange format.
**Rationale:** An implicit integer bit leaves twenty-three fraction bits.
**Formalization:** The exponent field has eight bits. -/
def singleFormat : Format := ⟨false, 24, 8, by decide, by decide⟩

/-- **Source:** Russinoff, §5.1, Def. 5.3.
**Definition:** The 64-bit double-precision interchange format.
**Rationale:** An implicit integer bit leaves fifty-two fraction bits.
**Formalization:** The exponent field has eleven bits. -/
def doubleFormat : Format := ⟨false, 53, 11, by decide, by decide⟩

/-- **Source:** Russinoff, §5.1, Def. 5.3.
**Definition:** The 80-bit double-extended format.
**Rationale:** The significand stores all sixty-four bits.
**Formalization:** The exponent field has fifteen bits. -/
def extendedFormat : Format := ⟨true, 64, 15, by decide, by decide⟩

private def leading (f : Format) : Nat :=
  if f.explicit then 2 ^ (f.precision - 1) else 0

/-- **Source:** Russinoff, §5.4, Def. 5.21.
**Definition:** Assemble the infinity fields with the requested sign.
**Rationale:** Use the maximal exponent with a zero fraction and a set explicit integer bit when required.
**Formalization:** `packFields` turns these fields into the final word. -/
def infinityFields (f : Format) (negative : Bool) : Fields f :=
  ⟨negative, maxExponent f, BitVec.ofNat f.significandWidth (leading f)⟩

/-- **Source:** Russinoff, §5.4, Def. 5.23.
**Definition:** Assemble the fields of the indefinite quiet NaN.
**Rationale:** The encoding has a negative sign and the quiet bit set.
**Formalization:** Start with the infinity fields and apply the quiet-bit operation. -/
def indefiniteNaN (f : Format) : BitVec f.width :=
  quietNaN (packFields (infinityFields f true))

private def finiteCandidate (f : Format) (negative : Bool) (x : Rat) : Fields f :=
  if x = 0 then zeroFields f negative else
    let exponent := binaryExponent x
    let biased := exponent + f.bias
    if biased ≤ 0 then
      let units := (x.abs / binaryScale (2 - (f.precision : Int) - f.bias)).floor.toNat
      ⟨negative, 0, BitVec.ofNat f.significandWidth units⟩
    else
      let units := (x.abs / binaryScale (exponent + 1 - f.precision)).floor.toNat
      let fraction := units - 2 ^ (f.precision - 1)
      ⟨negative, BitVec.ofInt f.exponentWidth biased,
        BitVec.ofNat f.significandWidth (leading f + fraction)⟩

/-- **Source:** Russinoff, §§5.2–5.3, Defs. 5.10, 5.14 and 5.18.
**Definition:** Encode an exact finite rational, using a separate sign for either zero.
**Rationale:** Choose the normal exponent or the denormal grid, then reject encodings whose value differs from the input.
**Formalization:** Nonzero inputs take the sign from their rational value. The check rejects overflow and values requiring rounding. -/
def encodeFinite (f : Format) (negativeZero : Bool) (x : Rat) : Option (Fields f) :=
  let negative := if x = 0 then negativeZero else decide (x < 0)
  let fields := finiteCandidate f negative x
  if decodeFinite fields = some (negative, x) then some (canonicalize fields) else none

/-- **Source:** Russinoff, §§5.2–5.3, Lemmas 5.3 and 5.9.
**Statement:** Every successful finite encoding decodes to its original exact value and sign.
**Proof:** Use the acceptance check and show that canonicalization preserves the decoding.
**Formalization:** The result is a soundness theorem for the executable option-valued encoder. -/
theorem encodeFinite_sound (f : Format) (negativeZero : Bool) (x : Rat) (fields : Fields f)
    (accepted : encodeFinite f negativeZero x = some fields) :
    decodeFinite fields = some ((if x = 0 then negativeZero else decide (x < 0)), x) := by
  let negative := if x = 0 then negativeZero else decide (x < 0)
  let candidate := finiteCandidate f negative x
  change (if decodeFinite candidate = some (negative, x)
    then some (canonicalize candidate) else none) = some fields at accepted
  by_cases h : decodeFinite candidate = some (negative, x)
  · rw [ite_eq_left h, Option.some.injEq] at accepted
    rw [← accepted, decode_canonicalize]
    exact h
  · simp [h] at accepted

/-- **Source:** Russinoff, §5.3, Def. 5.14.
**Statement:** Either sign of zero is accepted and encoded in the corresponding fields.
**Proof:** Candidate construction emits the zero fields, which satisfy the check and are already canonical.
**Formalization:** The requested sign is preserved by both encoding and decoding. -/
theorem encodeFinite_zero (f : Format) (negativeZero : Bool) :
    encodeFinite f negativeZero 0 = some (zeroFields f negativeZero) := by
  simp only [encodeFinite, finiteCandidate, reduceIte, decode_zero]
  simp [canonicalize, zeroFields, classify, explicitBit]

/-!
## Examples

In half precision, positive one has encoding `0x3c00`. The fraction
is zero and the exponent is 15, which equals the format bias.
The word `0x8000` instead has sign one and both magnitude fields zero.
The decoder returns those two signs separately even though the second
rational component of the latter result is zero.

```lean
import FormalArithmetic.Float.Format

open FormalArithmetic.Float
#eval decodeFinite (unpackFields (f := halfFormat) 0x3c00)
#eval decodeFinite (unpackFields (f := halfFormat) 0x8000)
```
-/

end FormalArithmetic.Float
