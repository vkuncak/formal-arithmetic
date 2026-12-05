import Init.Data.BitVec.Lemmas
import Init.Data.Int.Bitwise.Lemmas
import Init.Data.Rat.Lemmas
import Init.Omega

/-!
# Bit vectors and arithmetic interpretations

Suppose an adder returns the four bits `1101`. The wires alone cannot
tell you whether the answer is 13, $-3$, or a fraction. To read them,
you need to know their width, the weight of the high bit, and the
position of the binary point. The chapter follows one word through
these choices. Lean's `BitVec w` records the width. An unsigned
interpretation gives a value from zero to $2^w-1$.

## Bits, slices, and concatenation

A bus can carry several fields at once. To pick one out, count from
the least significant bit, numbered zero. A slice starting at bit $s$
with length $n$ corresponds to the book's inclusive slice $[s+n-1:s]$ for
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

### Route a field and put it back

A fixed slice in hardware is a choice of wires. Its output bit $i$ comes
from input bit $s+i$. For a one-bit output, Russinoff §2.2, Definition 2.3
specializes this wiring to a bit read. The theorem `bit_toNat_eq_slice`
connects Lean's Boolean bit read to the one-bit word. At a variable offset,
a shifter can bring the desired input wire to output bit zero. The
implementation `intSlice` models that shift followed by a width cut.
The book reduces modulo $2^{s+n}$ before dropping the low $s$ positions
(§2.1, Definition 2.2). `intSlice_toNat_book` shows that this ordering
and the shift-first ordering of `intSlice_toNat` give the same result.

The input's interpretation matters at the top of a word. The bits of
$-13$ have sign-extension ones above the four low bits `0011`.
Starting at bit 2 and reading three bits gives `100`, with value $4$.
Starting with the *unsigned* value of `0011` gives
`000` for the same slice. `intSlice_unsigned` connects that unsigned
case to Lean's zero-padded word slice.

Concatenation routes two buses into disjoint high and low positions
(§2.3, Definition 2.4). Joining three-bit `011` above four-bit `0010`
gives seven-bit `0110010`, of unsigned value $3\cdot16+2=50$.
`append_toNat` gives that arithmetic rule, with the weight determined
by the full **width** of the low input. Reverse the routing by extracting
four low and three high bits. `append_adjacent_slices` gives the reverse
join for any two adjacent slices. The same wiring pattern builds the
floating-point fields in `FormalArithmetic.Float.packFields` and
reads them back in `FormalArithmetic.Float.unpackFields`.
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
sign bit preserves the signed value. Widening with zeros preserves the
unsigned value. Wikipedia works through sign extension with concrete bit
patterns, and Lean's reference gives the corresponding word operations.
[Two’s complement](https://en.wikipedia.org/wiki/Two%27s_complement) · [Bitvectors in the Lean Language Reference](https://lean-lang.org/doc/reference/latest/Basic-Types/Bitvectors/)

### Choose a width before choosing a value

Russinoff §2.4, Definitions 2.5 and 2.6, interprets the same wires as
different integers. With the four-bit encoding `1101`, widen to six
bits by copying the sign wire twice. The result `111101` has unsigned
value $61$, and the signed correction in `signed_toInt` gives
$61-64=-3$. The additional high ones contribute $64-16$ to the
unsigned value, exactly the increase in the subtracted modulus.
`signExtend_toInt` gives this invariant for arbitrary widening
(Definition 2.7 and Lemma 2.36).

At four bits the signed endpoints are $-8$ and $7$. Encoding $8$
also produces `1000`, which decodes to $-8$. Use `signed_roundTrip`
when the intended integer lies in range, and `unsigned_roundTrip`
when interpreting the same encoding rule in the unsigned range
$[0,16)$ at four bits. An empty word carries the single value zero.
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

An integer adder can add fractions if both inputs count units of the
same size. A fixed-point format scales the underlying integer by
$2^{m-w}$, where $w$ is the word width and $m$ is the number of
positions before the binary point. The signed and unsigned formats use the same scale.
For a four-bit word `1101` with $m=2$, the unsigned value is $13/4$ and
the signed value is $-3/4$. With $m=-1$, the signed value is $-3/32$.
With $m=6$, the signed value is $-12$.

To recover the word, divide the encoded value by the scale and retain
the low bits of the resulting integer. The encoding operation below
also accepts points off the grid by taking the floor of their grid
coordinate. The round-trip laws concern exactly represented values.

### Read the lowest wire as a place weight

Russinoff §2.5, Definition 2.8, gives bit zero weight $2^{m-w}$.
The point is a convention about weights, so reinterpreting an existing
word with a different point position needs no extra gate. In a
datapath, aligning two such words first puts their bit-zero weights on
the same grid. For example, to add exact values with weights $1/4$
and $1/8$, keep the second grid and shift the first underlying
integer left one position, with enough width to keep its value.

The decoder is `unsignedFixed` or `signedFixed` depending on the
integer convention. The algorithm `encodeFixed` goes the other
way. Encoding $-13/16$ into four bits with $m=2$ first measures the
input in quarters, giving $-13/4$. The floor coordinate is $-4$,
encoded in four bits as `1100`. Decoding gives $-1$, the grid point
selected by the rule of `FormalArithmetic.Float.gridTruncate`.
The width cut comes after the floor, so an out-of-range coordinate
wraps as it does for an integer register. For an original word whose
value lies exactly on its grid, `encode_unsignedFixed` and
`encode_signedFixed` show how to recover all its bits.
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
