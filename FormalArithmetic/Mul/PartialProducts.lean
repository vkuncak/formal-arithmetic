import FormalArithmetic.Add.CarrySave
import FormalArithmetic.Mul.Recoding

/-!
# Partial products and carry-save reduction

The radix determines how many rows the compressor must handle and
which multiples must be ready at each row selector. Radix 4 needs
$0$, $x$ and $2x$ up to sign. Radix 8 adds $3x$ and $4x$. A shift
supplies $4x$, while forming $3x$ needs an addition of $x$ to $2x$.
The selected multiple shifts into the position of its digit group.

Every operation in the array is computed at the output width. A
negative partial product therefore uses its two's-complement residue.
Adding the rows modulo $2^W$ gives the low $W$ bits of the product,
one addition for each carry-save level followed by the final ripple
addition. A carry shifted out of a width-$W$ row has weight a multiple
of $2^W$ and does not change those low bits.

## Follow one row through the tree

`selectMultiple` models the multiplexer that chooses a multiple
from the digit. Following Equation (9.2) in §9.2, `partialProducts`
gives the row for digit $i$ weight $2^{ki}$ for groups of $k$ bits.
`selectMultiple_correct` states
the selector's modular contract, so even a negative digit can
be passed through the compressor as an ordinary width-$W$ word.
Each row and each intermediate word obeys the same modulus $2^W$.

Consider three 4-bit rows with unsigned values 13, 7, and 6.
The columnwise compressor `compress3` gives the XOR word
`1100` and the majority word `0111`. The latter represents
a carry in each indicated column, so it is shifted left once
before the next level. The two values 12 and 14 give the same
total 26. The final adder returns the low four bits `1010`.
This uses the full-adder identity of Chapter 8, Lemma 8.7.
`reduceRows_correct` extends it to the entire tree by showing
that every compression round preserves the sum of the rows
modulo the chosen width.

## Choose the entry point by the operand encoding

- **Signed word with complete two-bit groups.** Use `multiplySigned4`
  for §9.2. `multiplySigned4_correct` gives the low bits.
  `multiplySigned4_full` gives the signed product at the combined
  operand width for positive widths.
- **Unsigned word.** Use `multiplyUnsigned4` for §9.2 or
  `multiplyUnsigned8` for §9.5. Zero padding supplies the top sign bit.
  `multiplyUnsigned4_correct` and `multiplyUnsigned8_correct` give
  the exact unsigned product at the combined width.
- **Sum of two unsigned words.** Use `multiplyCarrySave` for §9.3
  and give the recoder an extra top group. `multiplyCarrySave_correct`
  gives the low product bits at the requested output width.
- **Packed two-bit selector codes.** Use `multiplyStatic` for §9.4.
  Prepare the codes with `staticCodeWord` for an in-range constant.
  `multiplyStatic_correct` gives the low product bits.
-/

namespace FormalArithmetic.Mul

private def compressRound {w : Nat} : List (BitVec w) → List (BitVec w)
  | a :: b :: c :: rest =>
    let (s, carry) := Add.compress3 a b c
    s :: (carry <<< 1) :: compressRound rest
  | rest => rest

private theorem compressRound_length_le {w : Nat} (rows : List (BitVec w)) :
    (compressRound rows).length ≤ rows.length := by
  match rows with
  | [] | [_] | [_, _] => simp [compressRound]
  | _ :: _ :: _ :: rest =>
    have := compressRound_length_le rest
    simp only [compressRound, List.length_cons]
    omega

private theorem compressRound_decreases {w : Nat} (a b c : BitVec w) (rest : List (BitVec w)) :
    (compressRound (a :: b :: c :: rest)).length < (a :: b :: c :: rest).length := by
  have := compressRound_length_le rest
  simp only [compressRound, List.length_cons]
  omega

/-- **Source:** Russinoff, §8.1, Fig. 8.4, and the Chapter 9 compression-tree construction.
**Definition:** Compress rows three at a time and add the last two with a carry-propagating adder.
**Rationale:** Compression reduces the number of rows before carry propagation.
**Formalization:** All rows and the result have the same width. -/
def reduceRows {w : Nat} : List (BitVec w) → BitVec w
  | [] => 0
  | [a] => a
  | [a, b] => (Add.addCarry a b false).1
  | a :: b :: c :: rest => reduceRows (compressRound (a :: b :: c :: rest))
termination_by rows => rows.length
decreasing_by exact compressRound_decreases a b c rest

private theorem addCarry_low {w : Nat} (a b : BitVec w) :
    (Add.addCarry a b false).1 = a + b := by
  have h := Add.addCarry_correct a b false
  simp only [Bool.toNat_false, Nat.add_zero] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (BitVec.isLt _)]

private theorem compressRound_sum {w : Nat} (rows : List (BitVec w)) :
    (compressRound rows).foldr (· + ·) 0 = rows.foldr (· + ·) 0 := by
  match rows with
  | [] | [_] | [_, _] => simp [compressRound]
  | a :: b :: c :: rest =>
    have h := Add.compress3_correct a b c
    have hWord := congrArg (BitVec.ofNat w) h
    have hShift (x : BitVec w) :
        BitVec.ofNat w (2 * x.toNat) = x <<< 1 := by
      rw [show 2 * x.toNat = x.toNat <<< 1 by simp [Nat.shiftLeft_eq, Nat.mul_comm]]
      apply BitVec.eq_of_toNat_eq
      simp
    simp only [hShift, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hWord
    simp only [compressRound, List.foldr_cons, compressRound_sum rest, ← BitVec.add_assoc]
    rw [hWord]

/-- **Source:** Russinoff, §8.1, Lemma 8.7, and the Chapter 9 compression-tree construction.
**Statement:** The reduced word is the modular sum of all rows.
**Proof:** A compression round preserves the modular sum. Induct on the decreasing number of rows.
**Formalization:** The reference fold uses fixed-width word addition. -/
theorem reduceRows_correct {w : Nat} (rows : List (BitVec w)) :
    reduceRows rows = rows.foldr (· + ·) 0 := by
  match rows with
  | [] | [_] => simp [reduceRows]
  | [a, b] => simp [reduceRows, addCarry_low]
  | a :: b :: c :: rest =>
    rw [reduceRows, reduceRows_correct, compressRound_sum]
termination_by rows.length
decreasing_by exact compressRound_decreases a b c rest

private def magnitudeMultiple {w : Nat} (x : BitVec w) : Nat → BitVec w
  | 1 => x
  | 2 => x <<< 1
  | 3 => x + (x <<< 1)
  | 4 => x <<< 2
  | _ => 0

/-- **Source:** Russinoff, §§9.2, 9.5.
**Definition:** Select a signed multiple of the multiplicand for one Booth digit.
**Rationale:** Shifts supply the power-of-two multiples and a shift plus addition supplies $3x$.
**Formalization:** The specification applies to digits between −4 and 4. -/
def selectMultiple {w : Nat} (x : BitVec w) : Int → BitVec w
  | .ofNat n => magnitudeMultiple x n
  | .negSucc n => -magnitudeMultiple x (n + 1)

private theorem shift_ofInt {w : Nat} (x : Int) (i : Nat) :
    (BitVec.ofInt w x) <<< i = BitVec.ofInt w (x * 2 ^ i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul]
  have h : (2 : Int) ^ i = ((2 ^ i : Nat) : Int) := by simp
  rw [h, BitVec.ofInt_natCast]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_twoPow]

private theorem magnitudeMultiple_correct {w : Nat} (x : Int) (n : Nat) (hn : n ≤ 4) :
    magnitudeMultiple (BitVec.ofInt w x) n = BitVec.ofInt w (x * (n : Int)) := by
  cases n with
  | zero => simp [magnitudeMultiple]
  | succ n =>
    cases n with
    | zero => simp [magnitudeMultiple]
    | succ n =>
      cases n with
      | zero =>
        change (BitVec.ofInt w x) <<< 1 = BitVec.ofInt w (x * 2)
        rw [shift_ofInt, Int.pow_one]
      | succ n =>
        cases n with
        | zero =>
          simp only [magnitudeMultiple, shift_ofInt, ← BitVec.ofInt_add]
          congr 1
          change x + x * 2 = x * 3
          omega
        | succ n =>
          have h : n = 0 := by omega
          subst n
          change (BitVec.ofInt w x) <<< 2 = BitVec.ofInt w (x * 4)
          rw [shift_ofInt, show (2 : Int) ^ (2 : Nat) = 4 by decide]

/-- **Source:** Russinoff, §§9.2, 9.5.
**Statement:** The selected word represents the exact signed multiple modulo the output width.
**Proof:** Check the nine possible Booth digits, using the word-add and shift equations.
**Formalization:** The output is an `ofInt` residue, so no signed overflow assumption is required. -/
theorem selectMultiple_correct {w : Nat} (x digit : Int)
    (range : -4 ≤ digit ∧ digit ≤ 4) :
    selectMultiple (BitVec.ofInt w x) digit = BitVec.ofInt w (x * digit) := by
  cases digit with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast] at range
    exact magnitudeMultiple_correct x n (by omega)
  | negSucc n =>
    have h : n + 1 ≤ 4 := by omega
    rw [selectMultiple, magnitudeMultiple_correct x (n + 1) h, ← BitVec.ofInt_neg]
    congr 1
    rw [Int.negSucc_eq, Int.mul_neg, Int.natCast_add, Int.ofNat_one]

/-- **Source:** Russinoff, §9.2, Eq. 9.2, and §9.5.
**Definition:** Emit one output-width partial product per digit.
**Rationale:** Shift every selected multiple by the digit's bit position.
**Formalization:** The highest digit is first in the list. -/
def partialProducts {w : Nat} (k : Nat) (x : BitVec w) (digit : Nat → Int) :
    Nat → List (BitVec w)
  | 0 => []
  | n + 1 => (selectMultiple x (digit n) <<< (k * n)) :: partialProducts k x digit n

/-- **Source:** Russinoff, §§9.2, 9.5.
**Statement:** Compressing the partial products gives the product of the multiplicand and the reconstructed multiplier, modulo $2^W$.
**Proof:** Match the modular sum of the rows to the weighted digit sum by induction.
**Formalization:** The same proof applies to signed, unsigned, and pre-recoded inputs. -/
theorem partialProducts_correct (w k : Nat) (x : Int) (digit : Nat → Int) (n : Nat)
    (range : ∀ i, -4 ≤ digit i ∧ digit i ≤ 4) :
    reduceRows (partialProducts k (BitVec.ofInt w x) digit n) =
      BitVec.ofInt w (x * weightedDigits k digit n) := by
  rw [reduceRows_correct]
  induction n with
  | zero => simp [partialProducts, weightedDigits]
  | succ n ih =>
    simp only [partialProducts, List.foldr_cons, ih, selectMultiple_correct x (digit n) (range n),
      shift_ofInt, ← BitVec.ofInt_add, weightedDigits]
    congr 1
    grind

/-- **Source:** Russinoff, §9.2.
**Definition:** Multiply a signed left operand by a signed radix-4 grouped multiplier.
**Rationale:** Convert the left operand to the output width and compress the selected rows.
**Formalization:** The caller chooses the number of low output bits. -/
def multiplySigned4 {m n : Nat} (w : Nat) (x : BitVec m) (y : BitVec (2 * n)) : BitVec w :=
  reduceRows (partialProducts 2 (BitVec.ofInt w x.toInt) (radix4Digit y) n)

/-- **Source:** Russinoff, §9.2, Eq. 9.2.
**Statement:** The signed radix-4 result gives the low bits of the exact signed product.
**Proof:** Compose the partial product theorem with reconstruction of the signed multiplier.
**Formalization:** The identity applies even to a product width too small for signed decoding. -/
theorem multiplySigned4_correct {m n : Nat} (w : Nat) (x : BitVec m) (y : BitVec (2 * n)) :
    multiplySigned4 w x y = BitVec.ofInt w (x.toInt * y.toInt) := by
  rw [multiplySigned4, partialProducts_correct, radix4_correct]
  intro i
  have := radix4_bounds y i
  omega

private theorem abs_toInt_le {w : Nat} (x : BitVec w) : x.toInt.natAbs ≤ 2 ^ (w - 1) := by
  have hLow := BitVec.le_toInt x
  have hHigh := BitVec.toInt_lt (x := x)
  have hCast : (2 : Int) ^ (w - 1) = ((2 ^ (w - 1) : Nat) : Int) := by simp
  rw [hCast] at hLow hHigh
  omega

/-- **Source:** Russinoff, §9.2, Eq. 9.2.
**Statement:** At the combined operand width, the signed radix-4 result decodes to the exact signed product.
**Proof:** The product magnitude is at most $2^{m-1}2^{2n-1}$, so an output of width $m+2n$ represents it exactly.
**Formalization:** Both inputs have positive width. The modular theorem also covers empty words. -/
theorem multiplySigned4_full {m n : Nat} (x : BitVec m) (y : BitVec (2 * n))
    (hm : 0 < m) (hn : 0 < n) :
    (multiplySigned4 (m + 2 * n) x y).toInt = x.toInt * y.toInt := by
  have hu := Int.mul_le_mul_of_natAbs_le (x := x.toInt) (y := y.toInt)
    (abs_toInt_le x) (abs_toInt_le y)
  have hl := Int.mul_le_mul_of_natAbs_le (x := -x.toInt) (y := y.toInt)
    (by simpa using abs_toInt_le x) (abs_toInt_le y)
  have hCast (k : Nat) : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by simp
  simp only [Int.neg_mul, hCast] at hu hl
  rw [← Int.pow_add] at hu hl
  have hp : 0 < (2 : Int) ^ (m - 1 + (2 * n - 1)) := Int.pow_pos (by decide)
  have hWidth : m + 2 * n - 1 = (m - 1 + (2 * n - 1)) + 1 := by omega
  rw [multiplySigned4_correct]
  apply BitVec.toInt_ofInt_eq_self (by omega)
  all_goals rw [hWidth, Int.pow_succ]; omega

private def groupsForUnsigned (k width : Nat) : Nat := width / k + 1

/-- **Source:** Russinoff, §9.2.
**Definition:** Compute the full-width unsigned product with radix-4 Booth digits.
**Rationale:** Pad the multiplier with high zeros to leave an unused sign bit.
**Formalization:** The result width is the sum of the operand widths. -/
def multiplyUnsigned4 {m n : Nat} (x : BitVec m) (y : BitVec n) : BitVec (m + n) :=
  let groups := groupsForUnsigned 2 n
  let wide := y.setWidth (2 * groups)
  reduceRows (partialProducts 2 (x.setWidth (m + n)) (radix4Digit wide) groups)

/-- **Source:** Russinoff, §9.5.
**Definition:** Compute the full-width unsigned product with radix-8 Booth digits.
**Rationale:** Use one digit per three bits and select $3x$ with a shift and addition.
**Formalization:** Zero padding gives a complete top group with a zero sign bit. -/
def multiplyUnsigned8 {m n : Nat} (x : BitVec m) (y : BitVec n) : BitVec (m + n) :=
  let groups := groupsForUnsigned 3 n
  let wide := y.setWidth (3 * groups)
  reduceRows (partialProducts 3 (x.setWidth (m + n)) (radix8Digit wide) groups)

private theorem unsignedProduct_full {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (BitVec.ofInt (m + n) ((x.toNat : Int) * y.toNat)).toNat = x.toNat * y.toNat := by
  rw [← Int.natCast_mul, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le x.isLt (Nat.le_of_lt y.isLt) (Nat.two_pow_pos n)

/-- **Source:** Russinoff, §9.2, Lemma 9.5.
**Statement:** The full-width radix-4 output is the exact unsigned product.
**Proof:** Use the unsigned digit reconstruction and the bound on the product of two words.
**Formalization:** The calculation keeps its full unsigned result even when its high bit is one. -/
theorem multiplyUnsigned4_correct {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (multiplyUnsigned4 x y).toNat = x.toNat * y.toNat := by
  have hPad : n < 2 * groupsForUnsigned 2 n := by unfold groupsForUnsigned; omega
  unfold multiplyUnsigned4
  rw [show x.setWidth (m + n) = BitVec.ofInt (m + n) (x.toNat : Int) by rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]]
  rw [partialProducts_correct, radix4_unsigned y hPad, unsignedProduct_full]
  intro i
  have := radix4_bounds (y.setWidth (2 * groupsForUnsigned 2 n)) i
  omega

/-- **Source:** Russinoff, §9.5, Lemmas 9.15–9.16.
**Statement:** The full-width radix-8 output is the exact unsigned product.
**Proof:** Use radix-8 digit reconstruction and require one spare sign bit.
**Formalization:** The proof covers partial top groups, unsigned maxima and empty operands. -/
theorem multiplyUnsigned8_correct {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (multiplyUnsigned8 x y).toNat = x.toNat * y.toNat := by
  have hPad : n < 3 * groupsForUnsigned 3 n := by unfold groupsForUnsigned; omega
  unfold multiplyUnsigned8
  rw [show x.setWidth (m + n) = BitVec.ofInt (m + n) (x.toNat : Int) by rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]]
  rw [partialProducts_correct, radix8_unsigned y hPad, unsignedProduct_full]
  exact radix8_bounds (y.setWidth (3 * groupsForUnsigned 3 n))

/-- **Source:** Russinoff, §9.3, Def. 9.2.
**Definition:** Multiply an unsigned operand by the value of a carry-save pair.
**Rationale:** Use the pair recoder directly, then select and compress the rows.
**Formalization:** `n+1` digit groups suffice for two width-$w$ words when $w ≤ 2n$. -/
def multiplyCarrySave {m w : Nat} (out n : Nat) (x : BitVec m) (a b : BitVec w) : BitVec out :=
  reduceRows (partialProducts 2 (x.setWidth out) (carrySaveDigit a b) (n + 1))

/-- **Source:** Russinoff, §9.3, Lemma 9.10.
**Statement:** The carry-save multiplier returns the product with the sum of its two input words, modulo the output width.
**Proof:** Reconstruct the sum from the recoded digits and apply the generic partial product theorem.
**Formalization:** Assume enough digit groups for both inputs and their carry. -/
theorem multiplyCarrySave_correct {m w : Nat} (out n : Nat) (x : BitVec m) (a b : BitVec w)
    (h : w ≤ 2 * n) :
    multiplyCarrySave out n x a b = BitVec.ofNat out (x.toNat * (a.toNat + b.toNat)) := by
  unfold multiplyCarrySave
  rw [← BitVec.ofNat_toNat out x, ← BitVec.ofInt_natCast, partialProducts_correct,
    carrySave_digits_correct a b h, ← Int.natCast_add, ← Int.natCast_mul, BitVec.ofInt_natCast]
  intro i
  have := carrySaveDigit_bounds a b i
  omega

/-- **Source:** Russinoff, §9.4, Def. 9.3.
**Definition:** Multiply an unsigned operand by a multiplier stored as two-bit static codes.
**Rationale:** Read the codes from the packed word and decode a row selector.
**Formalization:** The regular multiplier has no recoding carry chain at evaluation time. -/
def multiplyStatic {m n : Nat} (out : Nat) (x : BitVec m) (codes : BitVec (2 * n)) : BitVec out :=
  reduceRows (partialProducts 2 (x.setWidth out)
    (fun i => decodeStaticCode (codes.extractLsb' (2 * i) 2)) n)

/-- **Source:** Russinoff, §9.4, Lemmas 9.11–9.14.
**Statement:** A packed static multiplier yields the low bits of the exact unsigned product.
**Proof:** Use the reconstruction theorem for the stored code slices and then sum the selected rows.
**Formalization:** The actual multiplier must satisfy the book's static code bound. -/
theorem multiplyStatic_correct {m w n : Nat} (out : Nat) (x : BitVec m) (y : BitVec w)
    (bounded : y.toNat ≤ staticLimit n) :
    multiplyStatic out x (staticCodeWord y n) = BitVec.ofNat out (x.toNat * y.toNat) := by
  unfold multiplyStatic
  rw [← BitVec.ofNat_toNat out x, ← BitVec.ofInt_natCast, partialProducts_correct,
    staticCodeWord_correct y bounded, ← Int.natCast_mul, BitVec.ofInt_natCast]
  intro i
  have := staticCode_bounds ((staticCodeWord y n).extractLsb' (2 * i) 2)
  omega

/-!
For example, multiplying `1101₂` by `1011₂` in radix 8 yields an
eight-bit word with value 143. The two unsigned input widths determine
the work and the output width.

With the spare high bits, the multiplier's radix-8 digits are $3,1$.
The selector forms the first row $3(13)=13+26=39$. The second
row is $13$ shifted left by three places, giving 104. Their sum
is 143. This is the shift-and-add multiple that makes the radix-8
selector of §9.5 slightly richer than the radix-4 selector.

```lean
import FormalArithmetic.Mul.PartialProducts

open FormalArithmetic.Mul
#eval (multiplyUnsigned8 (0b1101 : BitVec 4) (0b1011 : BitVec 4)).toNat
```
-/

end FormalArithmetic.Mul
