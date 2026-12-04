import Init.Data.BitVec.Lemmas
import Init.Data.Int.Bitwise.Lemmas
import Init.Data.Rat.Lemmas
import Init.Omega

/-!
# Bit vectors and arithmetic interpretations

A word of width $w$ has an unsigned value between $0$ and $2^w-1$.
The word type remembers its width, so adding high zero bits changes its
type even though the unsigned value stays the same.

## Bits, slices, and concatenation

Bit zero is the least significant bit. A slice starting at bit $s$ with
length $n$ corresponds to the book's inclusive slice $[s+n-1:s]$ for
positive $n$. Using a length also gives a definite meaning to an empty
slice. Extracting the slice from a word drops its low $s$ bits and keeps
the next $n$. The same operation on a signed integer uses arithmetic
right shift, which fills high positions with the sign bit.

For example, $93=(1011101)_2$. Starting at bit 2 and taking three bits
produces $(111)_2=7$. The division-by-a-power-of-two rule computes
this value as $(93 / 4)\bmod 8$, with integer division.

When placing one word above another, multiply the upper word's unsigned
value by $2^n$, where $n$ is the lower word's width. This gives the
upper word precisely enough space for the lower word.
-/

namespace FormalArithmetic.Word

/-- **Source:** Russinoff, Chapter 2, §2.1, Definition 2.2 and Lemma 2.8.
**Definition:** Take the next `len` bits of an integer starting at bit `start`.
**Rationale:** Shift the desired bits to the low end before retaining them.
**Formalization:** Arithmetic right shift performs floor division. Encoding
the shifted integer at the output width keeps its low bits. -/
def intSlice (x : Int) (start len : Nat) : BitVec len :=
  BitVec.ofInt len (x >>> start)

/-- **Source:** Russinoff, Chapter 2, Lemma 2.8.
**Statement:** A slice is floor division by its starting-place weight followed
by a remainder modulo two raised to its length.
**Proof:** Interpret arithmetic right shift and two's-complement encoding.
**Formalization:** Euclidean division of an integer by a positive power of two
implements floor even when the input is negative. -/
theorem intSlice_toNat (x : Int) (start len : Nat) :
    ((intSlice x start len).toNat : Int) = (x / 2 ^ start) % 2 ^ len := by
  simp only [intSlice, BitVec.toNat_ofInt, Int.shiftRight_eq_div_pow, Int.natCast_pow,
    Int.cast_ofNat_Int]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.pow_ne_zero (by decide)))

/-- **Source:** Russinoff, Chapter 2, Definition 2.2.
**Statement:** Reducing to the low `start + len` bits and then dropping the
low `start` bits computes the same slice.
**Proof:** Divide the equation defining the longer remainder by the
starting-place weight. Both divisions have that factor in their denominator.
**Formalization:** The identity covers signed inputs and empty slices. -/
theorem intSlice_toNat_book (x : Int) (start len : Nat) :
    ((intSlice x start len).toNat : Int) = (x % 2 ^ (start + len)) / 2 ^ start := by
  rw [intSlice_toNat, Int.pow_add]
  have hs : (2 : Int) ^ start ≠ 0 := Int.pow_ne_zero (by decide)
  have hp : 0 ≤ (2 : Int) ^ start := Int.pow_nonneg (by decide)
  conv =>
    rhs
    rw [Int.emod_def, Int.mul_assoc, Int.sub_mul_ediv_left _ _ hs]
  rw [Int.emod_def, Int.ediv_ediv_of_nonneg hp]

/-- **Source:** Russinoff, Chapter 2, §2.1, Definition 2.2.
**Statement:** The integer slice agrees with the built-in word slice on
unsigned word values.
**Proof:** Right shift of the nonnegative integer is the natural-number
shift, and both widths keep the same low bits.
**Formalization:** Extraction extends the unsigned operand with zeros. -/
theorem intSlice_unsigned {w : Nat} (x : BitVec w) (start len : Nat) :
    intSlice x.toNat start len = x.extractLsb' start len := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have h := intSlice_toNat (x.toNat : Int) start len
  exact Int.ofNat_inj.mp (by simpa only [Int.natCast_emod, Int.natCast_ediv, Int.natCast_pow,
    Int.cast_ofNat_Int] using h)

/-- **Source:** Russinoff, Chapter 2, Definition 2.3.
**Statement:** An individual word bit is the unsigned value of a one-bit slice.
**Proof:** Both operations extract the bit at the starting position.
**Formalization:** An out-of-range index reads zero. -/
theorem bit_toNat_eq_slice {w : Nat} (x : BitVec w) (i : Nat) :
    (x.getLsbD i).toNat = (x.extractLsb' i 1).toNat := by
  have h : x.extractLsb' i 1 = BitVec.ofBool (x.getLsbD i) := by
    ext j hj
    have : j = 0 := by omega
    subst j
    simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofBool]
  rw [h, BitVec.toNat_ofBool]

/-- **Source:** Russinoff, Chapter 2, Lemma 2.10.
**Statement:** Two adjacent slices concatenate to the combined slice.
**Proof:** The bits below their boundary come from the lower slice, and
the bits at or above it come from the upper slice.
**Formalization:** The result width is the sum of the two lengths. -/
theorem append_adjacent_slices {w : Nat} (x : BitVec w) (start loLen hiLen : Nat) :
    (x.extractLsb' (start + loLen) hiLen ++ x.extractLsb' start loLen) =
      x.extractLsb' start (hiLen + loLen) :=
  BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' rfl

/-- **Source:** Russinoff, Chapter 2, Definition 2.4.
**Statement:** Concatenation adds the lower word to the upper word shifted by
the width of the lower word.
**Proof:** Shift and combine the disjoint bit positions.
**Formalization:** `++` is Lean's width-indexed word concatenation. -/
theorem append_toNat {hi lo : Nat} (x : BitVec hi) (y : BitVec lo) :
    (x ++ y).toNat = x.toNat * 2 ^ lo + y.toNat :=
  BitVec.toNat_append_eq_mul_add x y

/-!
## Unsigned and two's-complement words

An unsigned word represents its ordinary base-two value. A signed
two's-complement word gives its high bit a negative weight. If that bit
is set, the signed value is the unsigned value minus $2^w$. For example,
the four-bit word `1101` denotes unsigned 13 and signed $-3$.

Encoding an integer retains its low bits. Within the interval
$[-2^{w-1},2^{w-1})$ at positive width, decoding recovers the integer
exactly. Outside this range the encoding wraps. Widening by repeating the
sign bit keeps the signed value; widening with zeros keeps the unsigned
value.
-/

/-- **Source:** Russinoff, Chapter 2, Definitions 2.5 and 2.6.
**Statement:** The unsigned interpretation is the base-two value. The signed
interpretation subtracts the word modulus exactly when the high bit is set.
**Proof:** The high bit is set exactly when its unsigned value reaches half
the modulus.
**Formalization:** Lean uses `toNat` and `toInt`. The empty word denotes zero. -/
theorem signed_toInt {w : Nat} (x : BitVec w) :
    x.toInt = if x.msb then (x.toNat : Int) - 2 ^ w else (x.toNat : Int) := by
  simpa using BitVec.toInt_eq_msb_cond x

/-- **Source:** Russinoff, Chapter 2, Lemma 2.32.
**Statement:** At positive width, signed encoding and decoding recover any
integer in the signed representable range.
**Proof:** Two's-complement decoding chooses the signed representative of
the encoded residue.
**Formalization:** Require positive width because the empty word has no
sign bit and represents only zero. -/
theorem signed_roundTrip {w : Nat} (hw : 0 < w) (x : Int)
    (lower : -2 ^ (w - 1) ≤ x) (upper : x < 2 ^ (w - 1)) :
    (BitVec.ofInt w x).toInt = x :=
  BitVec.toInt_ofInt_eq_self hw lower upper

/-- **Source:** Russinoff, Chapter 2, Definition 2.5 and Lemma 2.1(c).
**Statement:** Unsigned encoding reduces modulo the word modulus. It retains
each value already representable at this width.
**Proof:** For a natural below the modulus, the remainder equals the input.
**Formalization:** `BitVec.ofNat` does the reduction. -/
theorem unsigned_roundTrip (w x : Nat) (h : x < 2 ^ w) :
    (BitVec.ofNat w x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- **Source:** Russinoff, Chapter 2, Definition 2.7 and Lemma 2.36.
**Statement:** Repeating the sign bit when widening preserves the signed value.
**Proof:** The new unsigned contribution, when present, cancels the change
in the modulus subtracted by the signed interpretation.
**Formalization:** The width inequality distinguishes widening from truncation. -/
theorem signExtend_toInt {w v : Nat} (x : BitVec w) (h : w ≤ v) :
    (x.signExtend v).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le h

/-!
## Fixed-point words

A fixed-point format scales the underlying integer by $2^{m-w}$, where
$w$ is the word width and $m$ is the number of positions before the
binary point. The signed and unsigned formats use the same scale.
For a four-bit word `1101` with $m=2$, the unsigned value is $13/4$ and
the signed value is $-3/4$. With $m=-1$, the signed value is $-3/32$.
With $m=6$, the signed value is $-12$.

To recover the word, divide the encoded value by the scale and retain
the low bits of the resulting integer. The encoding operation below
also accepts points off the grid by taking the floor of their grid
coordinate. The round-trip laws concern exactly represented values.
-/

/-- **Source:** Russinoff, Chapter 2, §2.5, Definition 2.8(a).
**Definition:** Scale the unsigned integer value by the binary-point weight.
**Rationale:** The scale is the weight of bit zero in the format.
**Formalization:** The exponent is signed, so the point can lie outside
the word. -/
def unsignedFixed {w : Nat} (x : BitVec w) (integerBits : Int) : Rat :=
  (x.toNat : Rat) * (2 : Rat) ^ (integerBits - (w : Int))

/-- **Source:** Russinoff, Chapter 2, §2.5, Definition 2.8(b).
**Definition:** Scale the two's-complement integer value by the binary-point weight.
**Rationale:** The signed format assigns a negative weight to the high bit.
**Formalization:** Use exact rational arithmetic for the scale and result. -/
def signedFixed {w : Nat} (x : BitVec w) (integerBits : Int) : Rat :=
  (x.toInt : Rat) * (2 : Rat) ^ (integerBits - (w : Int))

/-- **Source:** Russinoff, Chapter 2, §2.5, inverse of Definition 2.8 on its grid.
**Definition:** Divide by the place weight and encode the floor of the
grid coordinate in a word of width `w`.
**Rationale:** Dividing by the place weight recovers the underlying integer on the grid.
**Formalization:** The inverse is exact on the grid. Off-grid inputs
round down before wrapping to the requested width. -/
def encodeFixed (w : Nat) (integerBits : Int) (value : Rat) : BitVec w :=
  BitVec.ofInt w (value / (2 : Rat) ^ (integerBits - (w : Int))).floor

/-- **Source:** Russinoff, Chapter 2, §2.5, Definition 2.8(a).
**Statement:** Encoding an unsigned fixed-point value recovers its word.
**Proof:** Cancel the nonzero place weight, then encode the original
unsigned integer.
**Formalization:** No restriction on the point position is needed. -/
theorem encode_unsignedFixed {w : Nat} (x : BitVec w) (integerBits : Int) :
    encodeFixed w integerBits (unsignedFixed x integerBits) = x := by
  have hp : 0 < (2 : Rat) ^ (integerBits - (w : Int)) :=
    Rat.zpow_pos (by decide)
  simp only [encodeFixed, unsignedFixed, Rat.mul_div_cancel (Rat.ne_of_gt hp)]
  rw [← Rat.intCast_natCast, Rat.floor_intCast, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **Source:** Russinoff, Chapter 2, §2.5, Definition 2.8(b).
**Statement:** Encoding a signed fixed-point value recovers its word.
**Proof:** Cancel the place weight and use the two's-complement round trip.
**Formalization:** The result also holds for the empty word. -/
theorem encode_signedFixed {w : Nat} (x : BitVec w) (integerBits : Int) :
    encodeFixed w integerBits (signedFixed x integerBits) = x := by
  have hp : 0 < (2 : Rat) ^ (integerBits - (w : Int)) :=
    Rat.zpow_pos (by decide)
  simp only [encodeFixed, signedFixed, Rat.mul_div_cancel (Rat.ne_of_gt hp),
    Rat.floor_intCast, BitVec.ofInt_toInt]

end FormalArithmetic.Word
