import Init.Data.BitVec.Lemmas
import Init.Omega

/-!
# Logical operations on a word

AND sets a bit when both input bits are set. Inclusive OR sets it when
either input bit is set. Exclusive OR sets it when exactly one is set.
This lets us apply these operations to a field before or after extracting
it. The result is the same bit by bit.

On a word of width $w$, complement flips every one of its $w$ bits.
Its unsigned value is $2^w-1-x$, where $x$ is the input's unsigned
value. On an unbounded integer the same operation is $-x-1$. Retaining
the low $w$ bits of that integer gives the word complement, including
for a negative input.

For example, complementing the four-bit word `0011` gives `1100`
of unsigned value $12$, because $15-3=12$.
-/

namespace FormalArithmetic.Word

/-- **Source:** Russinoff, Chapter 3, Lemma 3.4(c)–(d).
**Statement:** Each bit of AND comes from the two corresponding bits,
and extracting a slice commutes with AND.
**Proof:** Each output bit follows the Boolean AND rule.
**Formalization:** The facts also hold for zero-padded slices. -/
theorem and_bits {w : Nat} (x y : BitVec w) (i start len : Nat) :
    (x &&& y).getLsbD i = (x.getLsbD i && y.getLsbD i) ∧
      (x &&& y).extractLsb' start len =
        (x.extractLsb' start len &&& y.extractLsb' start len) :=
  ⟨BitVec.getLsbD_and, BitVec.extractLsb'_and⟩

/-- **Source:** Russinoff, Chapter 3, Lemma 3.4(c)–(d).
**Statement:** Each bit of inclusive OR comes from the two corresponding
bits, and extracting a slice commutes with it.
**Proof:** Each output bit follows the Boolean inclusive OR rule.
**Formalization:** The facts also hold for zero-padded slices. -/
theorem or_bits {w : Nat} (x y : BitVec w) (i start len : Nat) :
    (x ||| y).getLsbD i = (x.getLsbD i || y.getLsbD i) ∧
      (x ||| y).extractLsb' start len =
        (x.extractLsb' start len ||| y.extractLsb' start len) :=
  ⟨BitVec.getLsbD_or, BitVec.extractLsb'_or⟩

/-- **Source:** Russinoff, Chapter 3, Lemma 3.4(c)–(d).
**Statement:** Each bit of exclusive OR comes from the two corresponding
bits, and extracting a slice commutes with it.
**Proof:** Each output bit follows the Boolean exclusive OR rule.
**Formalization:** The facts also hold for zero-padded slices. -/
theorem xor_bits {w : Nat} (x y : BitVec w) (i start len : Nat) :
    (x ^^^ y).getLsbD i = xor (x.getLsbD i) (y.getLsbD i) ∧
      (x ^^^ y).extractLsb' start len =
        (x.extractLsb' start len ^^^ y.extractLsb' start len) :=
  ⟨BitVec.getLsbD_xor, BitVec.extractLsb'_xor⟩

/-- **Source:** Russinoff, Chapter 3, Lemma 3.18.
**Statement:** The unsigned value of a complement is the distance to the
all-ones word, whose unsigned value is `2^w - 1`.
**Proof:** Exactly one of each pair of corresponding bits is set.
**Formalization:** The natural-number subtraction is exact because
the word fits its width. -/
theorem not_toNat {w : Nat} (x : BitVec w) :
    (~~~x).toNat = 2 ^ w - 1 - x.toNat :=
  BitVec.toNat_not

/-- **Source:** Russinoff, Chapter 3, Lemma 3.18.
**Statement:** A slice that fits inside the source word commutes with complement.
**Proof:** Show that every in-range bit in the slice is flipped. A slice
that ends at the high bit still fits.
**Formalization:** The width bound guarantees that no padded positions
are passed to the complement. -/
theorem extractLsb'_not {w : Nat} (x : BitVec w) (start len : Nat)
    (h : start + len ≤ w) :
    (~~~x).extractLsb' start len = ~~~(x.extractLsb' start len) := by
  ext i hi
  have hbit : start + i < w := by omega
  simp [← BitVec.getLsbD_eq_getElem, hi, hbit]

/-- **Source:** Russinoff, Chapter 3, Definition 3.2 and Lemma 3.18.
**Statement:** Encoding the integer complement produces the word complement.
**Proof:** A negative integer has the form `-n-1` for a natural `n`, so
encoding it gives the complement of the encoding of `n`. Use involution
for the case where the original input is negative.
**Formalization:** This includes the empty word. -/
theorem ofInt_not (w : Nat) (x : Int) :
    BitVec.ofInt w (-x - 1) = ~~~(BitVec.ofInt w x) := by
  cases x with
  | ofNat n =>
    have h : -(Int.ofNat n) - 1 = Int.negSucc n := by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [h, BitVec.ofInt_negSucc_eq_not_ofNat, Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
  | negSucc n =>
    have h : -Int.negSucc n - 1 = Int.ofNat n := by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [h, BitVec.ofInt_negSucc_eq_not_ofNat, Int.ofNat_eq_natCast, BitVec.ofInt_natCast,
      BitVec.not_not]

/-!
## Logical operations on signed integers

Imagine extending a nonnegative integer with arbitrarily many zeros
on the left. A negative integer $-n-1$ instead has the complementary
bits of the natural number $n$, including leading ones. Thus AND of two
negative integers is the complement of OR of their complementary
naturals. For a positive mask $a$, the bits kept from $a$ by a negative
operand $-n-1$ are the bits of $a$ that were absent from AND with $n$.
The word-level theorems make this reasoning precise at every finite
width. They connect the integer operators to the book's bit rules
without using recursion on a pair of signed operands.
-/

/-- **Source:** Russinoff, Chapter 3, Definition 3.1(a).
**Definition:** Take the bitwise AND of two unbounded integers.
**Rationale:** After taking the signs into account, only natural-number
bit operations are needed.
**Formalization:** `Int.negSucc n` has the bitwise complement of `n`. -/
def intAnd : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a ^^^ (a &&& b))
  | .negSucc a, .ofNat b => .ofNat (b ^^^ (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

/-- **Source:** Russinoff, Chapter 3, Lemma 3.4(a).
**Statement:** Keeping the low bits of an integer AND gives the AND of
the two low words.
**Proof:** Test corresponding bits for each combination of signs.
**Formalization:** The width is symbolic and both operands can be negative. -/
theorem ofInt_and (w : Nat) (x y : Int) :
    BitVec.ofInt w (intAnd x y) = (BitVec.ofInt w x &&& BitVec.ofInt w y) := by
  cases x <;> cases y
  all_goals
    simp only [intAnd, Int.ofNat_eq_natCast, BitVec.ofInt_natCast,
      BitVec.ofInt_negSucc_eq_not_ofNat, BitVec.ofNat_and, BitVec.ofNat_or, BitVec.ofNat_xor]
  all_goals
    ext i hi
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_xor,
      BitVec.getLsbD_or, BitVec.getLsbD_not, decide_eq_true_eq.mpr hi, Bool.true_and]
    first | rfl | grind

/-- **Source:** Russinoff, Chapter 3, Definition 3.1(b).
**Definition:** Take the bitwise inclusive OR of two unbounded integers.
**Rationale:** De Morgan's law expresses OR through AND and complements.
**Formalization:** Integer complement uses subtraction as in Definition 3.2. -/
def intOr (x y : Int) : Int :=
  -(intAnd (-x - 1) (-y - 1)) - 1

/-- **Source:** Russinoff, Chapter 3, Lemma 3.4(a).
**Statement:** Keeping the low bits of an integer OR gives the OR of
the two low words.
**Proof:** Apply the low-word rules for complement and AND, then use
De Morgan's law on the result.
**Formalization:** The width is symbolic and both operands can be negative. -/
theorem ofInt_or (w : Nat) (x y : Int) :
    BitVec.ofInt w (intOr x y) = (BitVec.ofInt w x ||| BitVec.ofInt w y) := by
  simp only [intOr, ofInt_not, ofInt_and, BitVec.not_and, BitVec.not_not]

/-- **Source:** Russinoff, Chapter 3, Definition 3.1(c).
**Definition:** Take the bitwise exclusive OR of two unbounded integers.
**Rationale:** Complementing both input bits preserves XOR. Complementing
just one input bit complements the result.
**Formalization:** Natural-number XOR performs the calculation on the
underlying nonnegative magnitudes or their complements. -/
def intXor : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

/-- **Source:** Russinoff, Chapter 3, Lemma 3.4(a).
**Statement:** Keeping the low bits of an integer XOR gives the XOR of
the two low words.
**Proof:** Test corresponding bits for each combination of signs.
**Formalization:** The width is symbolic and both operands can be negative. -/
theorem ofInt_xor (w : Nat) (x y : Int) :
    BitVec.ofInt w (intXor x y) = (BitVec.ofInt w x ^^^ BitVec.ofInt w y) := by
  cases x <;> cases y
  all_goals
    simp only [intXor, Int.ofNat_eq_natCast, BitVec.ofInt_natCast,
      BitVec.ofInt_negSucc_eq_not_ofNat, BitVec.ofNat_xor]
  all_goals
    ext i hi
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_xor, BitVec.getLsbD_not,
      decide_eq_true_eq.mpr hi, Bool.true_and]
    first | rfl | grind

end FormalArithmetic.Word
