import FormalArithmetic.Float.Normalization
import Init.Data.BitVec.Lemmas
import Init.Data.Rat.Lemmas
import Init.Omega
import Init.Grind.Tactics

/-!
# Floating-point fields and encodings

The half-precision words `0x0000` and `0x8000` both have numerical
value zero. A machine can still distinguish them, for instance when it
chooses the sign of an infinite reciprocal. To describe what an
instruction receives, we therefore keep the sign and the encoding class
alongside any exact numerical value. The raw fraction bits matter too
when an instruction propagates a NaN payload.

## From a word to its fields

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

In Russinoff §5.1, Definitions 5.1–5.4 and Figures 5.1–5.2 describe this
layout. `Format` records the precision, exponent width, and choice of
leading bit. `unpackFields` slices the sign from the top, the exponent from
the middle, and the significand from the bottom. `packFields` concatenates
the three in that order. The wiring is reversible on every word, as
`pack_unpack` and `unpack_pack` show. The named layouts `halfFormat`,
`singleFormat`, `doubleFormat`, and `extendedFormat` instantiate the same
operations. The first three use an implicit leading bit. The extended
format uses an explicit bit.

For a compact example, take an implicit format with $p=4$ and $q=3$.
In `0 011 101` the fields are sign zero, exponent three, and fraction five.
Exponent three equals the bias, so the normal exponent is zero. The
significand is $1.101$ in binary, giving the exact value $13/8$.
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

/-!
## The classification circuit

The same fraction bits can belong to a normal number, a subnormal
number, or a NaN. The exponent field tells the decoder which
interpretation to try. A reduction OR detects a nonzero exponent or
fraction, and a reduction AND detects the all-ones exponent. These are
the tests used by `classify`. An explicit format also supplies a wire
for the stored integer bit.

| Exponent field | Further test | `EncodingClass` |
| --- | --- | --- |
| Zero | Explicit integer bit is one | Pseudo-denormal |
| Zero | Integer bit absent or zero, fraction zero | Zero |
| Zero | Integer bit absent or zero, fraction nonzero | Denormal (subnormal) |
| Nonzero | Explicit integer bit is zero | Unsupported |
| Between the extremes | Integer bit implicit or set | Normal |
| All ones | Integer bit implicit or set, fraction zero | Infinity |
| All ones | Integer bit implicit or set, fraction nonzero, quiet bit clear | Signaling NaN |
| All ones | Integer bit implicit or set, quiet bit set | Quiet NaN |

The rows come from Definitions 5.5, 5.6, 5.13, and 5.20. Test the explicit
integer bit before interpreting the all-ones exponent. `classify_unsupported`
pins down that priority: an explicit word with a nonzero exponent and a
clear integer bit is unsupported even if its exponent is all ones. Copying
the sign independently keeps a negative zero distinguishable downstream.
-/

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

/-!
## Two scaling paths and the normal boundary

What happens to the spacing as the normal exponent runs out at the
bottom of its range? The two decoding formulas agree on the size of
the lowest step. Given the sign $s$ and exponent field $E$, the normal
decoder restores the leading bit to the fraction integer $F$. It scales this coefficient by the
weight of the least significant bit. The zero-exponent decoder uses the
stored significand integer $M$ directly and a fixed step. With bias $B$ from
`FormalArithmetic.Float.Format.bias`, these two paths are

$$
\begin{aligned}
\text{normal} &: (-1)^s(2^{p-1}+F)2^{E-B+1-p},\\
\text{zero exponent} &: (-1)^s M2^{2-p-B}.
\end{aligned}
$$

This is `decodeFinite`, corresponding to Definitions 5.8 and 5.15–5.16.
Both paths use the same step at the normal boundary. In the implicit seven-bit example,
the largest subnormal `0 000 111` is $7/32$ and the smallest normal
`0 001 000` is $8/32=1/4$. Consecutive values still differ by $1/32$ at
the transition. `zeroFields` supplies the two encodings at the bottom of
this grid, and `decode_zero` proves that each carries its stored sign
together with rational zero.

Filling the gap between the smallest normal and zero is called
*gradual underflow*. Goldberg illustrates its numerical effect with two
number lines in the section “Denormalized Numbers” of his tutorial. The
current term for a representable nonzero value in that gap is *subnormal*.
[Subnormal number on Wikipedia](https://en.wikipedia.org/wiki/Subnormal_number) · [Goldberg’s tutorial](https://doi.org/10.1145/103162.103163) · [Open reprint](https://docs.oracle.com/cd/E19957-01/806-3568/ncg_goldberg.html)
-/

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

/-!
An explicit format can represent one value twice. For example, with the
same precision and exponent widths but an explicit leading bit, the words
`0 000 1011` and `0 001 1011` both decode to $11/32$. The first is a
pseudo-denormal. The second uses the smallest normal exponent and the same
integer significand. `canonicalize` selects the second encoding by changing
only the exponent from zero to one, following the discussion after
Definition 5.16. `decode_canonicalize` guarantees the signed value is
preserved, and `canonicalize_idempotent` guarantees that another pass leaves
the fields at this canonical encoding.
-/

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

/-!
## Infinity, NaNs, and the quiet-bit mask

An all-ones exponent with a valid integer bit selects the special-value
path in Russinoff §5.4. A zero fraction gives infinity. A nonzero fraction
gives a NaN, whose highest fraction bit is reserved to distinguish signaling
from quiet. `infinityFields` builds the infinity encoding of either sign
(Definition 5.21). `indefiniteNaN` constructs the book's default quiet NaN
(Definition 5.23). Its sign is zero, its exponent and quiet bit are set,
and its remaining fraction bits are zero. In single precision the resulting
word is `0x7fc00000`.

When a NaN needs quieting, `quietNaN` ORs the entire word with a one-bit
mask at position $p-2$ (Definition 5.22). For the seven-bit example,
the signaling NaN `0 111 001` becomes `0 111 101`. The low payload bits
`01` survive, as do the sign and exponent. `quietNaN_bit` proves this
per-wire contract for any input word. Use `classify` to select when this
bit update should be applied as a NaN operation.
-/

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
**Rationale:** The default encoding has sign zero and the quiet bit set.
**Formalization:** Start with the infinity fields and apply the quiet-bit operation. -/
def indefiniteNaN (f : Format) : BitVec f.width :=
  quietNaN (packFields (infinityFields f false))

private def finiteCandidate (f : Format) (negative : Bool) (x : Rat) : Fields f :=
  if x = 0 then zeroFields f negative else
    let exponent := binaryExponent x
    let biased := exponent + f.bias
    if biased ≤ 0 then
      let units := (x.abs / binaryScale (2 - (f.precision : Int) - f.bias)).floor.toNat
      ⟨negative, 0, BitVec.ofNat f.significandWidth units⟩
    else
      let units := (x.abs / binaryScale (exponent + 1 - f.precision)).floor.toNat
      ⟨negative, BitVec.ofInt f.exponentWidth biased,
        BitVec.ofNat f.significandWidth units⟩

/-!
## Encoding by checking the inverse

`encodeFinite` accepts exact finite rationals. Its candidate stage handles
zero directly. For a nonzero magnitude, compute `binaryExponent` and add the
bias. A positive biased exponent selects the normal grid computed from that
exponent and the precision. Other exponents select the fixed subnormal grid.
In both cases, take the integer part of the magnitude divided by the grid
step. The low stored bits give the significand field. In an implicit
normal, this drops the leading one, which the decoder restores.

The candidate can lose bits when its fields are narrowed, or land on a grid
point below the desired magnitude. Decode the candidate and accept it only
when both the signed rational and the sign match. For the example with
$p=4$ and $q=3$, $3/32$ is accepted as `0 000 011`. The value $3/64$ is
between adjacent subnormals and fails the exact check. For an inexact
input, Chapter 6 uses `roundPrecision` in the normal range and the fixed
step of `roundDenormal` near zero. `encodeFinite` can then check whether
the rounded result belongs to the target format.

The grids follow Russinoff Definitions 5.10 and 5.18. `encodeFinite_sound`
checks acceptance in the direction of Lemmas 5.3 and 5.9. The reverse
direction is `encodeFinite_roundTrip`: decoding and re-encoding any
supported finite word recovers its canonical fields, including the
requested zero sign. `encode_normal_roundTrip` and `encode_denormal_roundTrip`
give this contract for the two grids separately.
-/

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

private theorem classify_normal_conditions {f : Format} (fields : Fields f)
    (hn : classify fields = .normal) :
    fields.exponent ≠ 0 ∧ fields.exponent ≠ maxExponent f ∧
      (f.explicit = true → explicitBit fields = true) := by
  unfold classify at hn
  repeat' first | split at hn | simp_all

private theorem classify_denormal_conditions {f : Format} (fields : Fields f)
    (hn : classify fields = .denormal) :
    fields.exponent = 0 ∧ fields.significand ≠ 0 ∧
      (f.explicit = true → explicitBit fields = false) := by
  unfold classify at hn
  repeat' first | split at hn | simp_all

private theorem sign_of_value (negative : Bool) (mag : Rat) (h : 0 < mag) :
    (signedValue negative mag ≠ 0) ∧
    decide (signedValue negative mag < 0) = negative ∧
    (signedValue negative mag).abs = mag := by
  cases negative
  · simp [signedValue, Rat.ne_of_gt h, Rat.not_lt.mpr (Rat.le_of_lt h), Rat.abs_of_nonneg (Rat.le_of_lt h)]
  · have hs : -mag < 0 := by simpa using Rat.neg_lt_neg h
    simp [signedValue, Rat.ne_of_lt hs, hs, Rat.abs_of_nonpos (Rat.le_of_lt hs)]

private theorem exponent_of_abs (x : Rat) : binaryExponent x.abs = binaryExponent x := by
  have h : x.abs.abs = x.abs := Rat.abs_of_nonneg Rat.abs_nonneg
  simp [binaryExponent, Rat.abs_eq_zero_iff, h]

private theorem significand_of_wide {f : Format} (fields : Fields f)
    (hn : f.explicit = true → explicitBit fields = true) :
    BitVec.ofNat f.significandWidth (wideMantissa fields) = fields.significand := by
  cases he : f.explicit with
  | true =>
    rw [← explicit_significand fields he (hn he), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | false =>
    have hw : f.significandWidth = f.precision - 1 := by simp [Format.significandWidth, he]
    apply BitVec.eq_of_toNat_eq
    simp only [wideMantissa, mantissa, BitVec.toNat_ofNat, BitVec.toNat_setWidth, hw]
    rw [Nat.add_mod_left, Nat.mod_mod, Nat.mod_eq_of_lt]
    simpa only [hw] using fields.significand.isLt

private theorem normalMagnitude_bounds {f : Format} (fields : Fields f) :
    let e : Int := (fields.exponent.toNat : Int) - f.bias
    let mag := (wideMantissa fields : Rat) * binaryScale (e + 1 - f.precision)
    binaryScale e ≤ mag ∧ mag < binaryScale (e + 1) := by
  let e : Int := (fields.exponent.toNat : Int) - f.bias
  let u := e + 1 - f.precision
  have hwp : f.precision = (f.precision - 1) + 1 := by have := f.precision_ge; omega
  have heq : e = (f.precision - 1 : Nat) + u := by omega
  have heq' : e + 1 = (f.precision : Int) + u := by omega
  have hn : (2 ^ (f.precision - 1) : Nat) ≤ wideMantissa fields := by
    unfold wideMantissa
    omega
  have hn' : wideMantissa fields < 2 ^ f.precision := by
    have h := (mantissa fields).isLt
    unfold wideMantissa
    rw [show 2 ^ f.precision = (2 ^ (f.precision - 1) : Nat) * 2 by conv => lhs; rw [hwp, Nat.pow_succ]]
    omega
  have hg (n : Nat) : binaryScale n = ((2 ^ n : Nat) : Rat) := by
    simp [binaryScale, Rat.zpow_natCast, Rat.natCast_pow]
  change binaryScale e ≤ (wideMantissa fields : Rat) * binaryScale u ∧
    (wideMantissa fields : Rat) * binaryScale u < binaryScale (e + 1)
  constructor
  · rw [heq, binaryScale_add, hg]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hn) (Rat.le_of_lt (binaryScale_pos u))
  · rw [heq', binaryScale_add, hg]
    exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hn') (binaryScale_pos u)

/-- **Source:** Russinoff, §5.2, Lemma 5.2 and its encoding identity.
**Statement:** Encoding the decoded value of any normal word restores all of its fields.
**Proof:** The normal significand bounds recover the exponent interval and division by the grid spacing recovers the integer significand.
**Formalization:** The spare zero-sign argument has no effect on a nonzero value. -/
theorem encode_normal_roundTrip {f : Format} (fields : Fields f)
    (hn : classify fields = .normal) (negativeZero : Bool) :
    encodeFinite f negativeZero (normalValue fields) = some fields := by
  obtain ⟨hexp, _, hbit⟩ := classify_normal_conditions fields hn
  let e : Int := (fields.exponent.toNat : Int) - f.bias
  let u := e + 1 - f.precision
  let mag := (wideMantissa fields : Rat) * binaryScale u
  have bounds : binaryScale e ≤ mag ∧ mag < binaryScale (e + 1) := normalMagnitude_bounds fields
  have hm : 0 < mag := by have := binaryScale_pos e; have := bounds.1; grind
  have hValue : normalValue fields = signedValue fields.negative mag := rfl
  obtain ⟨hnz, hneg, habs⟩ := sign_of_value fields.negative mag hm
  have he : binaryExponent (normalValue fields) = e := by
    rw [← exponent_of_abs (normalValue fields), hValue, habs]
    exact exponent_of_interval hm bounds.1 bounds.2
  have hb : e + (f.bias : Int) = (fields.exponent.toNat : Int) := by
    simp [e]
  have hpn : 0 < fields.exponent.toNat := by
    by_cases h : 0 < fields.exponent.toNat
    · exact h
    exfalso
    apply hexp
    apply BitVec.eq_of_toNat_eq
    change fields.exponent.toNat = 0
    omega
  have hCancel : (mag / binaryScale u).floor.toNat = wideMantissa fields := by
    unfold mag
    rw [Rat.mul_div_cancel (Rat.ne_of_gt (binaryScale_pos u))]
    change (((wideMantissa fields : Int) : Rat).floor).toNat = _
    simp [Rat.floor_intCast]
  have candidate : finiteCandidate f fields.negative (normalValue fields) = fields := by
    have hnz' : normalValue fields ≠ 0 := hValue ▸ hnz
    have hAbs' : (normalValue fields).abs = mag := hValue ▸ habs
    simp only [finiteCandidate, hnz', reduceIte, he, hb,
      show ¬(fields.exponent.toNat : Int) ≤ 0 by omega]
    change Fields.mk fields.negative (BitVec.ofInt f.exponentWidth (fields.exponent.toNat : Int))
      (BitVec.ofNat f.significandWidth (((normalValue fields).abs / binaryScale u).floor.toNat)) = _
    rw [hAbs', hCancel, significand_of_wide fields hbit, BitVec.ofInt_natCast,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hnz' : normalValue fields ≠ 0 := hValue ▸ hnz
  have hneg' : decide (normalValue fields < 0) = fields.negative := hValue ▸ hneg
  simp [encodeFinite, hnz', hneg', candidate, decodeFinite, hn, canonicalize]

private theorem denormal_significand_lt {f : Format} (fields : Fields f)
    (h : f.explicit = true → explicitBit fields = false) :
    fields.significand.toNat < 2 ^ (f.precision - 1) := by
  cases he : f.explicit with
  | false =>
    simpa [Format.significandWidth, he] using fields.significand.isLt
  | true =>
    have heq : f.significandWidth = f.precision := by simp [Format.significandWidth, he]
    have hm : fields.significand.msb = false := by
      rw [BitVec.msb_eq_getLsbD_last, congrArg (fun width : Nat => width - 1) heq]
      exact h he
    simpa only [heq] using BitVec.toNat_lt_of_msb_false hm

/-- **Source:** Russinoff, §5.3, Lemma 5.8 and its encoding identity.
**Statement:** Encoding the decoded value of any denormal word restores its fields.
**Proof:** Its significand is positive and below the implicit integer bit. Its value therefore lies on the denormal grid strictly below the normal range.
**Formalization:** The exact quotient by the denormal step recovers the stored significand. -/
theorem encode_denormal_roundTrip {f : Format} (fields : Fields f)
    (hn : classify fields = .denormal) (negativeZero : Bool) :
    encodeFinite f negativeZero (subnormalValue fields) = some fields := by
  obtain ⟨hexp, hsig, hbit⟩ := classify_denormal_conditions fields hn
  let u : Int := 2 - f.precision - f.bias
  let mag := (fields.significand.toNat : Rat) * binaryScale u
  have hNat : 0 < fields.significand.toNat := by
    by_cases h : 0 < fields.significand.toNat
    · exact h
    exfalso
    apply hsig
    apply BitVec.eq_of_toNat_eq
    change fields.significand.toNat = 0
    omega
  have hm : 0 < mag := Rat.mul_pos (Rat.natCast_lt_natCast.mpr hNat) (binaryScale_pos u)
  have hValue : subnormalValue fields = signedValue fields.negative mag := rfl
  obtain ⟨hnz, hneg, habs⟩ := sign_of_value fields.negative mag hm
  have hnz' : subnormalValue fields ≠ 0 := hValue ▸ hnz
  have habs' : (subnormalValue fields).abs = mag := hValue ▸ habs
  have upper : mag < binaryScale (1 - (f.bias : Int)) := by
    have hShift : (1 : Int) - f.bias = (f.precision - 1 : Nat) + u := by
      have := f.precision_ge
      dsimp [u]
      omega
    rw [hShift, binaryScale_add]
    have hScale : binaryScale (f.precision - 1 : Nat) =
        ((2 ^ (f.precision - 1) : Nat) : Rat) := by
      simp [binaryScale, Rat.zpow_natCast, Rat.natCast_pow]
    rw [hScale]
    exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr
      (denormal_significand_lt fields hbit)) (binaryScale_pos u)
  have hbiased : binaryExponent (subnormalValue fields) + (f.bias : Int) ≤ 0 := by
    by_cases h : binaryExponent (subnormalValue fields) + (f.bias : Int) ≤ 0
    · exact h
    have hscale := binaryScale_le (1 - (f.bias : Int)) (binaryExponent (subnormalValue fields)) (by omega)
    have hlow := (binaryExponent_bounds (subnormalValue fields) hnz').1
    rw [habs'] at hlow
    grind
  have hCancel : (mag / binaryScale u).floor.toNat = fields.significand.toNat := by
    unfold mag
    rw [Rat.mul_div_cancel (Rat.ne_of_gt (binaryScale_pos u))]
    change (((fields.significand.toNat : Int) : Rat).floor).toNat = _
    simp [Rat.floor_intCast]
  have candidate : finiteCandidate f fields.negative (subnormalValue fields) = fields := by
    simp only [finiteCandidate, hnz', reduceIte, hbiased]
    change Fields.mk fields.negative 0
      (BitVec.ofNat f.significandWidth (((subnormalValue fields).abs / binaryScale u).floor.toNat)) = _
    rw [habs', hCancel, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hexp]
  have hneg' : decide (subnormalValue fields < 0) = fields.negative := hValue ▸ hneg
  simp [encodeFinite, hnz', hneg', candidate, decodeFinite, hn, canonicalize]

private theorem classify_zero_conditions {f : Format} (fields : Fields f)
    (hn : classify fields = .zero) :
    fields.exponent = 0 ∧ fields.significand = 0 := by
  unfold classify at hn
  repeat' first | split at hn | simp_all

/-- **Source:** Russinoff, §§5.2–5.3, Lemmas 5.2, 5.8 and the pseudo-denormal decoding identity.
**Statement:** Every finite encoding decodes to a signed rational that the encoder accepts. The result is the canonical form of the encoding.
**Proof:** Use the normal and denormal round-trips. Convert aliases to their normal form first, and preserve the sign of zero explicitly.
**Formalization:** The premise is exactly the success of `decodeFinite`, so no additional representability hypothesis is needed. -/
theorem encodeFinite_roundTrip {f : Format} (fields : Fields f) (negative : Bool) (value : Rat)
    (h : decodeFinite fields = some (negative, value)) :
    encodeFinite f negative value = some (canonicalize fields) := by
  have hcanon := decode_canonicalize fields
  by_cases hp : classify fields = .pseudoDenormal
  · have hn := pseudo_to_normal fields hp
    rw [h] at hcanon
    simp only [decodeFinite, hn, Option.some.injEq, Prod.mk.injEq] at hcanon
    rw [← hcanon.2]
    exact encode_normal_roundTrip (canonicalize fields) hn negative
  · rw [show canonicalize fields = fields from ite_eq_right hp]
    cases hc : classify fields with
    | normal =>
      simp only [decodeFinite, hc, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact encode_normal_roundTrip fields hc negative
    | denormal =>
      simp only [decodeFinite, hc, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact encode_denormal_roundTrip fields hc negative
    | zero =>
      obtain ⟨he, hs⟩ := classify_zero_conditions fields hc
      simp only [decodeFinite, hc, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2, encodeFinite_zero]
      cases fields
      simp_all [zeroFields]
    | pseudoDenormal => contradiction
    | infinity | signalingNaN | quietNaN | unsupported =>
      simp [decodeFinite, hc] at h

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

The smaller implicit format from this chapter makes the normal boundary,
quieting operation, and exact-encoding check easy to try directly.

```lean
import FormalArithmetic.Float.Format

open FormalArithmetic.Float
def tiny : Format := ⟨false, 4, 3, by decide, by decide⟩

#eval decodeFinite (unpackFields (f := tiny) 0b0000111) -- some (false, 7/32)
#eval decodeFinite (unpackFields (f := tiny) 0b0001000) -- some (false, 1/4)
#eval classify (unpackFields (f := tiny) (quietNaN (f := tiny) 0b0111001))
-- quietNaN
#eval (encodeFinite tiny false (3/32)).map packFields -- some 0x3#7
#eval (encodeFinite tiny false (3/64)).map packFields -- none
```
-/

/-!
# Existence of finite encodings

The finite encoder checks its own inverse. This chapter supplies an existence
proof for each rounding grid. A normal coefficient occupies exactly the
precision bits. A smaller coefficient occupies the fixed subnormal grid.
When rounding up on the subnormal grid produces the implicit leading bit,
the result is the smallest normal and uses exponent field one. The same
arguments cover the x87 format, whose leading bit is stored explicitly.
-/

private theorem scale_nat (n : Nat) : binaryScale (n : Int) = ((2 ^ n : Nat) : Rat) := by
  simp [binaryScale, Rat.zpow_natCast, Rat.natCast_pow]

private theorem normalFields (f : Format) (s : Bool) (b m : Nat)
    (blo : 0 < b) (bhi : b < 2^f.exponentWidth - 1)
    (mlo : 2^(f.precision-1) ≤ m) (mhi : m < 2^f.precision) :
    ∃ fields : Fields f, decodeFinite fields =
      some (s,signedValue s ((m : Rat) * binaryScale ((b : Int)-f.bias+1-f.precision))) := by
  let w := BitVec.ofNat f.significandWidth m
  let z : Fields f := ⟨s,BitVec.ofNat f.exponentWidth b,w⟩
  have bz : z.exponent.toNat = b := by
    change (BitVec.ofNat f.exponentWidth b).toNat = b
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have z0 : z.exponent ≠ 0#f.exponentWidth := by intro h; rw [h, BitVec.toNat_zero] at bz; omega
  have zmax : z.exponent ≠ maxExponent f := by
    intro h
    rw [h, maxExponent, BitVec.toNat_allOnes] at bz
    omega
  have phase : f.precision - 1 + 1 = f.precision := by have := f.precision_ge; omega
  have pow : 2^f.precision = 2^(f.precision-1)*2 := by
    conv => lhs; rw [← phase, Nat.pow_succ]
  have lead : m.testBit (f.precision-1) = true := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le mlo
    have ilt : i < 2^(f.precision-1) := by omega
    rw [hi, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ilt]
    rfl
  have zb (he : f.explicit = true) : explicitBit z = true := by
    have wz : f.significandWidth = f.precision := by simp [Format.significandWidth, he]
    unfold explicitBit
    change (BitVec.ofNat f.significandWidth m).getLsbD (f.precision-1) = true
    rw [BitVec.getLsbD_ofNat, wz]
    simp [show f.precision - 1 < f.precision by omega, lead]
  have hc : classify z = .normal := by
    cases he : f.explicit
    · simp [classify, he, z0, zmax]
    · simp [classify, he, zb he, z0, zmax]
  have hm : wideMantissa z = m := by
    have wlow : f.precision-1 ≤ f.significandWidth := by
      unfold Format.significandWidth
      split <;> omega
    have div : m % 2^(f.precision-1) = m-2^(f.precision-1) := by
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le mlo
      rw [hi, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i < 2^(f.precision-1))]
      omega
    simp only [wideMantissa, mantissa]
    change 2^(f.precision-1)+(w.setWidth (f.precision-1)).toNat = m
    rw [BitVec.toNat_setWidth]
    have hm' : w.toNat % 2^(f.precision-1) = m % 2^(f.precision-1) := by
      dsimp only [w]
      rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 wlow)]
    rw [hm',div]
    omega
  refine ⟨z, ?_⟩
  simp only [decodeFinite, hc, normalValue, hm, bz]
  rfl

private theorem denormalFields (f : Format) (s : Bool) (m : Nat)
    (lo : 0 < m) (hi : m < 2^(f.precision-1)) :
    ∃ fields : Fields f, decodeFinite fields =
      some (s,signedValue s ((m : Rat)*binaryScale (2-(f.precision : Int)-f.bias))) := by
  let z : Fields f := ⟨s,0,BitVec.ofNat f.significandWidth m⟩
  have wlow : f.precision-1 ≤ f.significandWidth := by
    unfold Format.significandWidth
    split <;> omega
  have hz : z.significand.toNat = m := by
    change (BitVec.ofNat f.significandWidth m).toNat = m
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi
      (Nat.pow_le_pow_right (by decide) wlow))]
  have hne : z.significand ≠ 0#f.significandWidth := by intro h; rw [h,BitVec.toNat_zero] at hz; omega
  have hb : explicitBit z = false := by
    unfold explicitBit
    change (BitVec.ofNat f.significandWidth m).getLsbD (f.precision-1) = false
    simp [BitVec.getLsbD_ofNat,Nat.testBit_lt_two_pow hi]
  have hc : classify z = .denormal := by
    unfold classify
    rw [hb]
    have zz : z.exponent = 0 := rfl
    simp [zz,hne]
  refine ⟨z, ?_⟩
  unfold decodeFinite
  rw [hc]
  simp only [subnormalValue, hz]
  rfl

private theorem signed_abs (x : Rat) : signedValue (decide (x<0)) x.abs = x := by
  by_cases n : x<0
  · simp [signedValue,n,Rat.abs_of_nonpos (Rat.le_of_lt n)]
  · simp [signedValue,n,Rat.abs_of_nonneg (Rat.not_lt.mp n)]

private theorem abs_index (x : Rat) (i : Int) (u : Int) (h : x = (i : Rat)*binaryScale u) :
    x.abs = (i.natAbs : Rat)*binaryScale u := by
  let a : Rat := i.natAbs
  have pos : 0 ≤ a * binaryScale u := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (binaryScale_pos _))
  by_cases nonneg : 0 ≤ i
  · have ha : (i : Rat) = a := by
      change (i : Rat) = (i.natAbs : Rat)
      exact_mod_cast (Int.eq_natAbs_of_nonneg nonneg)
    rw [h,ha,Rat.abs_of_nonneg pos]
  · have ha : (i : Rat) = -a := by
      change (i : Rat) = -(i.natAbs : Rat)
      have ie := Int.eq_neg_natAbs_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge nonneg))
      simpa only [Rat.intCast_neg, Rat.intCast_natCast] using congrArg (fun j : Int => (j : Rat)) ie
    rw [h,ha,Rat.neg_mul,Rat.abs_of_nonpos (by grind : -(a*binaryScale u) ≤ 0),Rat.neg_neg]

/-- **Source:** Russinoff §§4.2 and 5.2, normal encoding.
**Statement:** A precision-exact nonzero value in a normal exponent binade has a finite encoding.
**Proof:** Scale its exact grid coefficient into the precision interval and read the exponent field.
**Formalization:** The proof also applies to a format with a stored leading bit. -/
theorem encodeFinite_of_precisionExact (f : Format) (signOfZero : Bool) (x : Rat)
    (nz : x ≠ 0) (exactness : precisionExact x f.precision)
    (low : 1 ≤ binaryExponent x + f.bias) (high : binaryExponent x ≤ f.bias) :
    ∃ fields, encodeFinite f signOfZero x = some fields := by
  obtain ⟨i, grid⟩ := (precisionExact_iff_grid x f.precision).mp exactness
  let e := binaryExponent x
  let b := (e+(f.bias : Int)).toNat
  let u := e+1-f.precision
  have bu : (b : Int) = e + f.bias := by dsimp [b]; omega
  have range := binaryExponent_bounds x nz
  have mag : x.abs = (i.natAbs : Rat)*binaryScale u := abs_index x i u grid
  have h₁ : binaryScale e = ((2^(f.precision-1) : Nat) : Rat)*binaryScale u := by
    have := f.precision_ge
    rw [show e = ((f.precision-1 : Nat) : Int)+u by dsimp [u]; omega,
      binaryScale_add, scale_nat]
  have h₂ : binaryScale (e+1) = ((2^f.precision : Nat) : Rat)*binaryScale u := by
    rw [show e+1 = (f.precision : Int)+u by dsimp [u]; omega,binaryScale_add,scale_nat]
  change binaryScale e ≤ x.abs ∧ x.abs < binaryScale (e+1) at range
  rw [mag,h₁,h₂] at range
  have mlo := Rat.natCast_le_natCast.mp (Rat.le_of_mul_le_mul_right range.1 (binaryScale_pos u))
  have mhi := Rat.natCast_lt_natCast.mp ((Rat.mul_lt_mul_right (binaryScale_pos u)).mp range.2)
  have biased : 2^f.exponentWidth - 1 = 2*f.bias+1 := by
    unfold Format.bias
    have hw := f.exponentWidth_ge
    have hpos := Nat.two_pow_pos (f.exponentWidth-1)
    conv => lhs; rw [show f.exponentWidth = f.exponentWidth-1+1 by omega, Nat.pow_succ]
    omega
  have blo : 0 < b := by change 1 ≤ e + f.bias at low; omega
  have bhi : b < 2^f.exponentWidth - 1 := by
    change e ≤ f.bias at high
    omega
  obtain ⟨z, eval⟩ := normalFields f (decide (x<0)) b i.natAbs blo bhi mlo mhi
  have dec : decodeFinite z = some (decide (x<0),x) := by
    rw [eval, bu, show e + (f.bias : Int) - f.bias + 1 - f.precision = u by dsimp [u]; omega,
      ← mag, signed_abs]
  refine ⟨canonicalize z, ?_⟩
  have rt := encodeFinite_roundTrip _ _ _ dec
  have same : encodeFinite f signOfZero x = encodeFinite f (decide (x<0)) x := by
    simp [encodeFinite,nz]
  rw [same,rt]

/-- **Source:** Russinoff §§5.2–5.3 and §6.4, normal boundary.
**Statement:** Every value on the smallest fixed grid through the smallest normal has a finite encoding.
**Proof:** Treat zero directly. Use a subnormal coefficient below the boundary and exponent field one at equality.
**Formalization:** The sign-of-zero argument is used only when the coefficient vanishes. -/
theorem encodeFinite_of_smallGrid (f : Format) (signOfZero : Bool) (x : Rat)
    (cap : x.abs ≤ binaryScale (1-(f.bias : Int)))
    (grid : ∃ i : Int, x = (i : Rat)*binaryScale (2-(f.precision : Int)-f.bias)) :
    ∃ fields, encodeFinite f signOfZero x = some fields := by
  by_cases nz : x=0
  · rw [nz]
    exact ⟨_,encodeFinite_zero _ _⟩
  obtain ⟨i,hi⟩ := grid
  let u : Int := 2-f.precision-f.bias
  let t := 2^(f.precision-1)
  have mag : x.abs = (i.natAbs : Rat)*binaryScale u := abs_index x i u hi
  have same : binaryScale (1-(f.bias : Int)) = (t : Rat)*binaryScale u := by
    have := f.precision_ge
    rw [show (1 : Int)-f.bias = ((f.precision-1 : Nat) : Int)+u by dsimp [u]; omega,
      binaryScale_add,scale_nat]
  rw [mag,same] at cap
  have coeff : i.natAbs ≤ t := Rat.natCast_le_natCast.mp (Rat.le_of_mul_le_mul_right cap (binaryScale_pos u))
  have nonzero : 0 < i.natAbs := by
    by_cases z : i=0
    · simp [z] at hi
      exact False.elim (nz hi)
    · omega
  have c : ∃ z : Fields f, decodeFinite z = some (decide (x<0),signedValue (decide (x<0)) x.abs) := by
    by_cases equal : i.natAbs=t
    · have hp : t < 2^f.precision := by
        have h := f.precision_ge
        have pos := Nat.two_pow_pos (f.precision-1)
        dsimp [t]
        conv => rhs; rw [show f.precision = f.precision-1+1 by omega,Nat.pow_succ]
        omega
      have bound : 1 < 2^f.exponentWidth-1 := by
        have := Nat.pow_le_pow_right (by decide : 0<2) f.exponentWidth_ge
        omega
      obtain ⟨z,hz⟩ := normalFields f (decide (x<0)) 1 i.natAbs (by decide) bound
        (Nat.le_of_eq equal.symm) (equal ▸ hp)
      refine ⟨z,?_⟩
      rw [hz,mag]
      have exp : (1 : Int)-f.bias+1-f.precision = u := by dsimp [u]; omega
      simp only [Int.ofNat_one, exp]
    · obtain ⟨z,hz⟩ := denormalFields f (decide (x<0)) i.natAbs nonzero (by omega)
      exact ⟨z,by rw [hz,mag]⟩
  obtain ⟨z,hz⟩ := c
  rw [signed_abs] at hz
  refine ⟨canonicalize z,?_⟩
  simpa only [encodeFinite,nz,ite_false] using encodeFinite_roundTrip z (decide (x<0)) x hz

/-- **Source:** Russinoff §5.2, normal grid at the highest finite exponent.
**Statement:** The largest finite magnitude has an encoding with either sign.
**Proof:** Use the all-ones significand and the greatest ordinary exponent.
**Formalization:** The exponent field is twice the format bias. -/
theorem encodeFinite_largest (f : Format) (z sign : Bool) :
    let x := ((2^f.precision-1 : Nat) : Rat)*binaryScale ((f.bias : Int)+1-f.precision)
    ∃ fields, encodeFinite f z (if sign then -x else x) = some fields := by
  have exponent : 2^f.exponentWidth-1=2*f.bias+1 := by
    unfold Format.bias
    have hw := f.exponentWidth_ge
    have hpos := Nat.two_pow_pos (f.exponentWidth-1)
    conv => lhs; rw [show f.exponentWidth=f.exponentWidth-1+1 by omega,Nat.pow_succ]
    omega
  have biasPos : 0<f.bias := by
    unfold Format.bias
    have hw := f.exponentWidth_ge
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤f.exponentWidth-1 by omega)
    omega
  have width : 2^f.precision=2^(f.precision-1)*2 := by
    have hp := f.precision_ge
    conv => lhs; rw [show f.precision=f.precision-1+1 by omega,Nat.pow_succ]
  have q := Nat.two_pow_pos (f.precision-1)
  obtain ⟨a,h⟩ := normalFields f sign (2*f.bias) (2^f.precision-1)
    (by omega) (by omega) (by omega) (by omega)
  let x := ((2^f.precision-1 : Nat) : Rat)*binaryScale ((f.bias : Int)+1-f.precision)
  have cast : ((2*f.bias : Nat) : Int)-f.bias+1-f.precision = (f.bias : Int)+1-f.precision := by
    simp only [Int.natCast_mul]
    omega
  rw [cast] at h
  change decodeFinite a = some (sign,signedValue sign x) at h
  have hx : 0<x := Rat.mul_pos (Rat.natCast_lt_natCast.mpr (show 0 < 2^f.precision-1 by omega)) (binaryScale_pos _)
  have hnz := (sign_of_value sign x hx).1
  refine ⟨canonicalize a,?_⟩
  have rt := encodeFinite_roundTrip _ _ _ h
  have same : encodeFinite f z (signedValue sign x) = encodeFinite f sign (signedValue sign x) := by
    simp [encodeFinite,hnz]
  change encodeFinite f z (signedValue sign x) = _
  rw [same,rt]

/-- **Source:** Russinoff §§5.2–5.3, finite magnitude bounds.
**Statement:** Every nonzero decoded finite number lies at or above one unit
of the subnormal grid and strictly below the binade past the largest exponent.
**Proof:** A normal word satisfies its exponent interval. A subnormal word
has a nonzero, sub-precision coefficient. Canonicalization handles aliases.
**Formalization:** Both bounds are on the unsigned magnitude of the signed value. -/
theorem decodeFinite_magnitude_bounds {f : Format} (fields : Fields f) (s : Bool) (x : Rat)
    (hx : decodeFinite fields = some (s,x)) (nz : x≠0) :
    binaryScale (2-(f.precision : Int)-f.bias) ≤ x.abs ∧
      x.abs < binaryScale ((f.bias : Int)+1) := by
  let a := canonicalize fields
  have dec : decodeFinite a = some (s,x) := (decode_canonicalize fields).trans hx
  have np : classify a ≠ .pseudoDenormal := by
    by_cases h : classify fields = .pseudoDenormal
    · rw [pseudo_to_normal fields h]
      decide
    · simpa only [a,canonicalize,ite_eq_right h] using h
  have hp := f.precision_ge
  have exp : 2^f.exponentWidth-1=2*f.bias+1 := by
    unfold Format.bias
    have hw := f.exponentWidth_ge
    have hpos := Nat.two_pow_pos (f.exponentWidth-1)
    conv => lhs; rw [show f.exponentWidth=f.exponentWidth-1+1 by omega,Nat.pow_succ]
    omega
  cases hc : classify a with
  | normal =>
    have value : normalValue a = x := by simpa only [decodeFinite,hc,Option.map_some,Option.some.injEq] using congrArg (Option.map Prod.snd) dec
    obtain ⟨lo,hi,_⟩ := classify_normal_conditions a hc
    have l : 0<a.exponent.toNat := by
      by_cases ok : a.exponent.toNat=0
      · exact False.elim (lo (BitVec.eq_of_toNat_eq ok))
      · omega
    have top : a.exponent.toNat<2^f.exponentWidth-1 := by
      have hh := a.exponent.isLt
      by_cases eq : a.exponent.toNat=2^f.exponentWidth-1
      · exact False.elim (hi (BitVec.eq_of_toNat_eq (by simpa [maxExponent] using eq)))
      · omega
    let e : Int := (a.exponent.toNat : Int)-f.bias
    let mag := (wideMantissa a : Rat)*binaryScale (e+1-f.precision)
    have bound : binaryScale e ≤ mag ∧ mag < binaryScale (e+1) := normalMagnitude_bounds a
    have pos : 0<mag := Std.lt_of_lt_of_le (binaryScale_pos _) bound.1
    have hvalue : x=signedValue a.negative mag := value.symm
    rw [hvalue,(sign_of_value a.negative mag pos).2.2]
    exact ⟨Rat.le_trans (binaryScale_le _ _ (by dsimp [e]; omega)) bound.1,
      Std.lt_of_lt_of_le bound.2 (binaryScale_le _ _ (by dsimp [e]; omega))⟩
  | denormal =>
    have value : subnormalValue a = x := by simpa only [decodeFinite,hc,Option.map_some,Option.some.injEq] using congrArg (Option.map Prod.snd) dec
    obtain ⟨_,hn,hb⟩ := classify_denormal_conditions a hc
    have pos : 0<a.significand.toNat := by
      by_cases h : a.significand.toNat=0
      · exact False.elim (hn (BitVec.eq_of_toNat_eq h))
      · omega
    have cap := denormal_significand_lt a hb
    let u : Int := 2-f.precision-f.bias
    let mag := (a.significand.toNat : Rat)*binaryScale u
    have hpos : 0<mag := Rat.mul_pos (Rat.natCast_lt_natCast.mpr pos) (binaryScale_pos _)
    have hvalue : x=signedValue a.negative mag := value.symm
    rw [hvalue,(sign_of_value a.negative mag hpos).2.2]
    constructor
    · have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr pos) (Rat.le_of_lt (binaryScale_pos u))
      simpa [mag] using h
    · have h := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr cap) (binaryScale_pos u)
      rw [← scale_nat,← binaryScale_add] at h
      exact Std.lt_of_lt_of_le h (binaryScale_le _ _ (by dsimp [u]; omega))
  | zero =>
    simp only [decodeFinite,hc,Option.some.injEq,Prod.mk.injEq] at dec
    exact False.elim (nz dec.2.symm)
  | pseudoDenormal => exact False.elim (np hc)
  | unsupported | infinity | signalingNaN | quietNaN => simp [decodeFinite,hc] at dec

/-- **Source:** Russinoff §5.3, pseudo-denormal encodings.
**Statement:** An implicit format cannot have a pseudo-denormal word.
**Proof:** The pseudo-denormal class requires the leading bit to be explicit.
**Formalization:** This rules out that class for all three Arm formats. -/
theorem classify_ne_pseudo_of_implicit {f : Format} (fields : Fields f) (h : f.explicit = false) :
    classify fields ≠ .pseudoDenormal := by
  intro hc
  have b := ((classify_pseudo fields).mp hc).2.1
  rw [h] at b
  contradiction

/-- **Source:** Russinoff §§5.2–5.3, largest finite normal.
**Statement:** A decoded finite magnitude is at most the maximum normal magnitude.
**Proof:** Canonicalize aliases. Bound the coefficient by the all-ones precision
word and the low-bit exponent by the maximum finite exponent.
**Formalization:** The result includes zero and subnormals. -/
theorem decodeFinite_magnitude_le_max {f : Format} (fields : Fields f) (s : Bool) (x : Rat)
    (hx : decodeFinite fields = some (s,x)) :
    x.abs ≤ ((2^f.precision-1 : Nat) : Rat)*binaryScale ((f.bias : Int)+1-f.precision) := by
  let a := canonicalize fields
  have dec : decodeFinite a = some (s,x) := (decode_canonicalize fields).trans hx
  have np : classify a ≠ .pseudoDenormal := by
    by_cases h : classify fields = .pseudoDenormal
    · rw [pseudo_to_normal fields h]
      decide
    · simpa only [a,canonicalize,ite_eq_right h] using h
  have pp := f.precision_ge
  have two : 2^f.precision = 2^(f.precision-1)*2 := by
    conv => lhs; rw [show f.precision=f.precision-1+1 by omega,Nat.pow_succ]
  have exp : 2^f.exponentWidth-1=2*f.bias+1 := by
    unfold Format.bias
    have hw := f.exponentWidth_ge
    have hp := Nat.two_pow_pos (f.exponentWidth-1)
    conv => lhs; rw [show f.exponentWidth=f.exponentWidth-1+1 by omega,Nat.pow_succ]
    omega
  have bound (n : Nat) (e : Int) (nf : n≤2^f.precision-1)
      (ef : e≤(f.bias : Int)+1-f.precision) (sgn : Bool) :
      (signedValue sgn ((n : Rat)*binaryScale e)).abs ≤
        ((2^f.precision-1 : Nat) : Rat)*binaryScale ((f.bias : Int)+1-f.precision) := by
    have nn : 0 ≤ (n : Rat)*binaryScale e :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (binaryScale_pos _))
    have mag : (signedValue sgn ((n : Rat)*binaryScale e)).abs = (n : Rat)*binaryScale e := by
      cases sgn <;> simp [signedValue,Rat.abs_of_nonneg nn]
    rw [mag]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (binaryScale_le _ _ ef) Rat.natCast_nonneg)
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr nf) (Rat.le_of_lt (binaryScale_pos _)))
  cases hc : classify a with
  | normal =>
    have value : normalValue a=x := by
      simpa only [decodeFinite,hc,Option.map_some,Option.some.injEq] using congrArg (Option.map Prod.snd) dec
    have hn := (classify_normal_conditions a hc).2.1
    have top : a.exponent.toNat < 2^f.exponentWidth-1 := by
      have h := a.exponent.isLt
      by_cases eq : a.exponent.toNat=2^f.exponentWidth-1
      · exact False.elim (hn (BitVec.eq_of_toNat_eq (by simpa [maxExponent] using eq)))
      · omega
    have coefficient : wideMantissa a ≤ 2^f.precision-1 := by
      have hv := (mantissa a).isLt
      unfold wideMantissa
      omega
    rw [← value]
    exact bound (wideMantissa a) _ coefficient (by omega) _
  | denormal =>
    have value : subnormalValue a=x := by
      simpa only [decodeFinite,hc,Option.map_some,Option.some.injEq] using congrArg (Option.map Prod.snd) dec
    have lim := denormal_significand_lt a (classify_denormal_conditions a hc).2.2
    have bias : 1 ≤ f.bias := by
      unfold Format.bias
      have b := f.exponentWidth_ge
      have b' := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤f.exponentWidth-1 by omega)
      omega
    rw [← value]
    exact bound a.significand.toNat _ (by omega) (by omega) _
  | zero =>
    simp only [decodeFinite,hc,Option.some.injEq,Prod.mk.injEq] at dec
    rw [← dec.2,Rat.abs_zero]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (binaryScale_pos _))
  | pseudoDenormal => exact False.elim (np hc)
  | unsupported | infinity | signalingNaN | quietNaN => simp [decodeFinite,hc] at dec

end FormalArithmetic.Float
