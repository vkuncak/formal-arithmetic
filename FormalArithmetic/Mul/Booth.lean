import Init.Data.BitVec.Lemmas
import Init.Grind.Tactics
import Init.Omega

/-!
# Booth recoding

In ordinary binary multiplication, a multiplier of 31 asks for five
shifted copies of the multiplicand. Yet $31X=32X-X$ needs just two
signed terms. Booth recoding makes this observation local. A run of
ones from position $i$ through $j-1$ contributes $2^j-2^i$, so its
boundaries supply the two signed digits in radix 2. Grouping two
or three adjacent radix-2 digits gives radix 4 or 8 and reduces the
number of partial-product positions.

Number the bits from the least significant end. The bit below position
zero is zero. A signed $n$-bit input needs $n$ radix-2 digits. For grouped
digits, sign-extend a signed input to a whole group or zero-extend an
unsigned input with a spare top bit. Both choices determine the meaning
of the highest digit, where it is easy to lose a sign correction.

## From a bit pattern to a product

Let $X$ be the multiplicand, let $d_i$ be digit $i$ of the multiplier,
and let $r=2^k$ be the radix. The recoder gives the multiplier as
$\sum_i d_i r^i$. A row selector supplies $Xd_i$, the wiring shifts
that multiple left by $ki$ places, and a compressor tree adds the
aligned rows. The three verification steps follow those same
boundaries. `weightedDigits` reconstructs the multiplier,
`selectMultiple_correct` connects the selected multiple to its digit,
and `reduceRows_correct` connects compression to fixed-width
addition. `partialProducts_correct` puts the three steps together.
Sections 9.2 and 9.5 also give row layouts that inject sign and
completion bits into the array.

## What the overlapping windows do

For the positive four-bit word `0111`, the transition from the
implicit low zero to the first one supplies $-1$, while the transition
back to zero supplies $+8$. The two interior ones need no selected
multiple. This is the radix-2 recoder of §9.1, Figure 9.1 and
`radix2Digit`. The window for radix 4 reads two new bits and the
highest bit of the previous window. By combining adjacent radix-2
digits, `radix4Digit` returns $-1,2$ for this example, with weights
$1,4$. A radix-8 window advances three bits and still overlaps
by one. With zero padding, `radix8Digit` gives $-1,1$ with weights
$1,8$. In each case the digits are listed from low to high.

The window equations are Definition 9.1 and Definition 9.4.
Their implementations need only a small truth table. In radix 4
the possible nonzero magnitudes are 1 and 2, which select $X$
and a shifted copy. Radix 8 can use fewer rows, and its selector
also needs $3X$, computed by adding $X$ to $2X$. The digit bounds
are proved in `radix4_bounds` and `radix8_bounds`. The signed
value identities are `radix2_correct`, `radix4_correct`, and
`radix8_correct`. The unsigned proofs `radix4_unsigned` and
`radix8_unsigned` place a zero above the highest data bit so the
top group has the required nonnegative interpretation.

Booth’s original paper explains why comparing adjacent multiplier
bits handles negative two’s-complement inputs. Wikipedia traces the
registers through a small signed product. [A Signed Binary Multiplication Technique](https://doi.org/10.1093/qjmam/4.2.236) ·
[Open paper](https://www.ece.ucdavis.edu/~bbaas/281/papers/Booth.1951.pdf) ·
[Booth’s multiplication algorithm](https://en.wikipedia.org/wiki/Booth%27s_multiplication_algorithm)
-/

namespace FormalArithmetic.Mul

private def bit {w : Nat} (y : BitVec w) (i : Nat) : Int :=
  (y.getLsbD i).toNat

private def previousBit {w : Nat} (y : BitVec w) : Nat → Int
  | 0 => 0
  | i + 1 => bit y i

/-- **Source:** Russinoff, §9.1, Fig. 9.1.
**Definition:** The radix-2 digit at position $i$ is $y[i-1]-y[i]$, with $y[-1]=0$.
**Rationale:** A digit is nonzero exactly when successive bits differ.
**Formalization:** Use a separate accessor for the bit below position zero. -/
def radix2Digit {w : Nat} (y : BitVec w) (i : Nat) : Int :=
  previousBit y i - bit y i

/-- **Source:** Russinoff, §9.2, Def. 9.1.
**Definition:** The radix-4 digit at position $i$ is $y[2i-1]+y[2i]-2y[2i+1]$.
**Rationale:** Two adjacent radix-2 digits combine into one digit in the range $[-2,2]$.
**Formalization:** Use zero for bits below and above the supplied word. -/
def radix4Digit {w : Nat} (y : BitVec w) (i : Nat) : Int :=
  previousBit y (2 * i) + bit y (2 * i) - 2 * bit y (2 * i + 1)

/-- **Source:** Russinoff, §9.5, Def. 9.4.
**Definition:** The radix-8 digit at position $i$ is $y[3i-1]+y[3i]+2y[3i+1]-4y[3i+2]$.
**Rationale:** Three adjacent radix-2 digits combine into one digit in the range $[-4,4]$.
**Formalization:** Read four adjacent bits and use integer coefficients. -/
def radix8Digit {w : Nat} (y : BitVec w) (i : Nat) : Int :=
  previousBit y (3 * i) + bit y (3 * i) + 2 * bit y (3 * i + 1) - 4 * bit y (3 * i + 2)

/-- **Source:** Russinoff, §§9.1, 9.2 and 9.5.
**Definition:** Sum the first `n` digits, where digit `i` has weight $2^{ki}$.
**Rationale:** The weights restore the original bit positions.
**Formalization:** The step `k` is the group size in bits. -/
def weightedDigits (k : Nat) (digit : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => weightedDigits k digit n + 2 ^ (k * n) * digit n

/-!
## Worked example

As a signed four-bit word, `1001` represents $-7$. Its two radix-4
digits, from low to high, are 1 and −2. Their weighted sum is
$1+4(-2)=-7$. For unsigned use the same bits represent 9. Zero
extension to six bits adds a third digit of 1 and the weighted sum
becomes $1+4(-2)+16=9$.

```lean
import FormalArithmetic.Mul.Booth

open FormalArithmetic.Mul
#eval (List.range 2).map (radix4Digit (0b1001 : BitVec 4))
#eval (List.range 3).map (radix4Digit (0b001001 : BitVec 6))
```
-/

private theorem bit_bounds {w : Nat} (y : BitVec w) (i : Nat) :
    0 ≤ bit y i ∧ bit y i ≤ 1 := by
  unfold bit
  cases y.getLsbD i <;> decide

private theorem previousBit_bounds {w : Nat} (y : BitVec w) (i : Nat) :
    0 ≤ previousBit y i ∧ previousBit y i ≤ 1 := by
  cases i with
  | zero => simp [previousBit]
  | succ i => exact bit_bounds y i

/-- **Source:** Russinoff, §9.1, Fig. 9.1.
**Statement:** A radix-2 digit is between $-1$ and $1$.
**Proof:** It is the difference of two bits.
**Formalization:** The interval is over integers. -/
theorem radix2_bounds {w : Nat} (y : BitVec w) (i : Nat) :
    -1 ≤ radix2Digit y i ∧ radix2Digit y i ≤ 1 := by
  have := previousBit_bounds y i
  have := bit_bounds y i
  unfold radix2Digit
  omega

/-- **Source:** Russinoff, §9.2, Fig. 9.2.
**Statement:** A radix-4 digit is between $-2$ and $2$.
**Proof:** The two positive weights sum to 2 and the negative weight is $-2$.
**Formalization:** Bound each read independently in the integer interval $[0,1]$. -/
theorem radix4_bounds {w : Nat} (y : BitVec w) (i : Nat) :
    -2 ≤ radix4Digit y i ∧ radix4Digit y i ≤ 2 := by
  have := previousBit_bounds y (2 * i)
  have := bit_bounds y (2 * i)
  have := bit_bounds y (2 * i + 1)
  unfold radix4Digit
  omega

/-- **Source:** Russinoff, §9.5, Def. 9.4.
**Statement:** A radix-8 digit is between $-4$ and $4$.
**Proof:** The positive weights sum to 4 and the negative weight is $-4$.
**Formalization:** Use the weight of each bit to bound the sum. -/
theorem radix8_bounds {w : Nat} (y : BitVec w) (i : Nat) :
    -4 ≤ radix8Digit y i ∧ radix8Digit y i ≤ 4 := by
  have := previousBit_bounds y (3 * i)
  have := bit_bounds y (3 * i)
  have := bit_bounds y (3 * i + 1)
  have := bit_bounds y (3 * i + 2)
  unfold radix8Digit
  omega

private theorem previousBit_low_msb {w : Nat} (y : BitVec w) (n : Nat) :
    previousBit y n = ((y.setWidth n).msb.toNat : Int) := by
  cases n with
  | zero => simp [previousBit, BitVec.msb_eq_getLsbD_last]
  | succ n =>
    simp [previousBit, bit, BitVec.msb_eq_getLsbD_last]

private theorem low_value {w : Nat} (y : BitVec w) (n : Nat) :
    (y.setWidth n).toInt =
      ((y.setWidth n).toNat : Int) - 2 ^ n * previousBit y n := by
  rw [previousBit_low_msb, BitVec.toInt_eq_msb_cond]
  cases (y.setWidth n).msb <;> simp

private theorem low_value_succ {w : Nat} (y : BitVec w) (n : Nat) :
    (y.setWidth (n + 1)).toInt = (y.setWidth n).toInt + 2 ^ n * radix2Digit y n := by
  rw [low_value, low_value y n, BitVec.setWidth_succ (i := n) y, BitVec.toNat_cons']
  simp only [previousBit, radix2Digit, bit, Nat.shiftLeft_eq, Int.natCast_add, Int.natCast_mul,
    Int.natCast_pow, Int.pow_succ]
  grind only [Int.mul_comm]

private theorem radix2_prefix {w : Nat} (y : BitVec w) (n : Nat) :
    weightedDigits 1 (radix2Digit y) n = (y.setWidth n).toInt := by
  induction n with
  | zero => simp [weightedDigits, BitVec.toInt_zero_length]
  | succ n ih => rw [weightedDigits, ih, Nat.one_mul, low_value_succ]

/-- **Source:** Russinoff, §9.1.
**Statement:** The weighted radix-2 digits reconstruct the signed multiplier.
**Proof:** Extend the signed low prefix by one bit. Its former sign bit moves into
the unsigned part while the new sign bit is subtracted. Their difference is the
new radix-2 digit. The identity holds also for the empty word.
**Formalization:** Use the two’s-complement interpretation `BitVec.toInt`. -/
theorem radix2_correct {w : Nat} (y : BitVec w) :
    weightedDigits 1 (radix2Digit y) w = y.toInt := by
  simpa using radix2_prefix y w

private theorem radix4_group {w : Nat} (y : BitVec w) (i : Nat) :
    radix4Digit y i = radix2Digit y (2 * i) + 2 * radix2Digit y (2 * i + 1) := by
  simp [radix4Digit, radix2Digit, previousBit]
  omega

private theorem radix8_group {w : Nat} (y : BitVec w) (i : Nat) :
    radix8Digit y i =
      radix2Digit y (3 * i) + 2 * radix2Digit y (3 * i + 1) + 4 * radix2Digit y (3 * i + 2) := by
  simp [radix8Digit, radix2Digit, previousBit]
  omega

private theorem radix4_prefix {w : Nat} (y : BitVec w) (n : Nat) :
    weightedDigits 2 (radix4Digit y) n = weightedDigits 1 (radix2Digit y) (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weightedDigits, ih, radix4_group, Nat.mul_succ]
    simp only [weightedDigits, Nat.one_mul, Int.pow_succ]
    grind

private theorem radix8_prefix {w : Nat} (y : BitVec w) (n : Nat) :
    weightedDigits 3 (radix8Digit y) n = weightedDigits 1 (radix2Digit y) (3 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weightedDigits, ih, radix8_group, Nat.mul_succ]
    simp only [weightedDigits, Nat.one_mul, Int.pow_succ]
    grind

/-- **Source:** Russinoff, §9.2, Lemma 9.1.
**Statement:** With two bits per group, the radix-4 digits reconstruct the signed input.
**Proof:** Substitute the corresponding pair of radix-2 digits into each group.
**Formalization:** The input type specifies an integer number of two-bit groups. -/
theorem radix4_correct {n : Nat} (y : BitVec (2 * n)) :
    weightedDigits 2 (radix4Digit y) n = y.toInt := by
  rw [radix4_prefix, radix2_correct]

/-- **Source:** Russinoff, §9.5, Def. 9.4.
**Statement:** With three bits per group, the radix-8 digits reconstruct the signed input.
**Proof:** Substitute the corresponding triple of radix-2 digits into each group.
**Formalization:** The input type specifies an integer number of three-bit groups. -/
theorem radix8_correct {n : Nat} (y : BitVec (3 * n)) :
    weightedDigits 3 (radix8Digit y) n = y.toInt := by
  rw [radix8_prefix, radix2_correct]

/-- **Source:** Russinoff, §§9.2 and 9.5.
**Statement:** A spare zero sign bit makes the radix-4 signed recoding recover the
unsigned input. This covers every input of width strictly below the grouped width.
**Proof:** Widen with zeros and apply the signed result.
**Formalization:** `setWidth` inserts high zero bits. -/
theorem radix4_unsigned {w n : Nat} (y : BitVec w) (padding : w < 2 * n) :
    weightedDigits 2 (radix4Digit (y.setWidth (2 * n))) n = (y.toNat : Int) := by
  rw [radix4_correct]
  simpa using (BitVec.toInt_setWidth'_of_lt padding (x := y))

/-- **Source:** Russinoff, §9.5, Lemma 9.15.
**Statement:** A spare zero sign bit makes the radix-8 signed recoding recover the
unsigned input, including the book's width $3n-1$.
**Proof:** Widen with zeros and apply the signed result.
**Formalization:** The strict width bound places a zero in the sign bit. -/
theorem radix8_unsigned {w n : Nat} (y : BitVec w) (padding : w < 3 * n) :
    weightedDigits 3 (radix8Digit (y.setWidth (3 * n))) n = (y.toNat : Int) := by
  rw [radix8_correct]
  simpa using (BitVec.toInt_setWidth'_of_lt padding (x := y))

end FormalArithmetic.Mul
