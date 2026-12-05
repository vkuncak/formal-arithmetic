import FormalArithmetic.Mul.CorrectedRows
import FormalArithmetic.Mul.SignedCorrectedRows
import FormalArithmetic.Mul.PartialProducts

/-!
# Compressing the corrected arrays

Where does the excess power of two in the corrected row sum go? Every
circuit row has the output width, so a whole period vanishes when the
low product bits are retained. Keeping the rows as natural numbers in
the proof makes their aligned fields visible. The compressor then
preserves their sum modulo the output width, connecting the row
identities to the wires at the output of the tree.

## Trace the corrected carry-save product

Use $X=5$ at width 3 and the two four-bit multiplier words 15 and 11.
The three radix-4 digits from `carrySaveDigit` are $-2,-1,2$,
so the selected multiples before correction are $-10,-5,10$
at weights $1,4,16$. In the corrected unsigned layout, those
three rows have values 53, 169, and 932 from low to high.
Each is a nonnegative bit pattern. Together they sum to
$1154=130+2^{10}$, and the ten-bit compressor output is 130,
the product $5(15+11)$. The correction bits go through the
same compressor as the payload.

`compressArray_correct` turns a row-sum identity into a compressor
result. This gives the end-to-end product theorems
`correctedMultiplySigned4_correct` for the signed radix-4 array in
Figure 9.3 and `correctedMultiplyUnsigned8_correct` for the unsigned
radix-8 array in Figure 9.5 with a spare high sign bit. For the redundant
multiplier in §9.3, `correctedMultiplyCarrySave_correct` gives
the product modulo the array width and requires the width condition
that leaves a group for the final carry. In the unsigned radix-4
layout, `correctedUnsignedRows_correct` can be paired directly with
`compressArray_correct` once the digit source's value, range, and
nonnegative top digit have been established.

```lean
import FormalArithmetic.Mul.CorrectedMultiplier

open FormalArithmetic.Mul
#eval (correctedMultiplyCarrySave 2 (5 : BitVec 3) (15 : BitVec 4) 11).toNat
```
-/

namespace FormalArithmetic.Mul

/-- **Source:** Russinoff, Chapter 9, partial-product arrays.
**Definition:** Limit every row to the output width and compress to one word.
**Rationale:** The lost top bits are multiples of the output period, so they do not affect the result.
**Formalization:** Reuse the same reducer as for the directly selected multiples. -/
def compressArray (width : Nat) (rows : List Nat) : BitVec width :=
  reduceRows (rows.map (BitVec.ofNat width))

/-- **Source:** Russinoff, §8.1 and Chapter 9.
**Statement:** Array compression preserves the natural row sum modulo the output width.
**Proof:** The fixed-width addition fold commutes with converting the natural sum to a word.
**Formalization:** All intermediate carry-save stages are inside the verified reducer. -/
theorem compressArray_correct (width : Nat) (rows : List Nat) :
    compressArray width rows = BitVec.ofNat width rows.sum := by
  rw [compressArray, reduceRows_correct]
  induction rows with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, List.foldr_cons, ih, List.sum_cons, BitVec.ofNat_add]

/-- **Source:** Russinoff, §9.2, Figure 9.3.
**Definition:** Multiply two signed operands by generating and compressing the corrected radix-4 array.
**Rationale:** The sign correction is formed in the rows before the compressor tree.
**Formalization:** The output width is the sum of the operand widths. -/
def correctedMultiplySigned4 {w : Nat} (n : Nat) (x : BitVec (w + 1)) (y : BitVec (2 * (n + 1))) :
    BitVec (w + 1 + 2 * (n + 1)) :=
  compressArray _ (correctedSignedRows x (radix4Digit y) n)

/-- **Source:** Russinoff, §9.2, Lemma 9.3.
**Statement:** The corrected signed array and compressor produce the exact signed product.
**Proof:** Apply modular compression followed by the correction-array identity and the full-width signed bound.
**Formalization:** The output is decoded by `BitVec.toInt`. -/
theorem correctedMultiplySigned4_correct {w : Nat} (n : Nat)
    (x : BitVec (w + 1)) (y : BitVec (2 * (n + 1))) :
    (correctedMultiplySigned4 n x y).toInt = x.toInt * y.toInt := by
  rw [correctedMultiplySigned4, compressArray_correct, correctedSignedRows_correct,
    ← multiplySigned4_correct]
  exact multiplySigned4_full x y (by omega) (by omega)

/-- **Source:** Russinoff, §9.3, Lemma 9.10.
**Definition:** Multiply with a carry-save multiplier using injected correction bits.
**Rationale:** Generate the digit rows directly from the redundant inputs.
**Formalization:** The output uses the corrected array width. -/
def correctedMultiplyCarrySave {w v : Nat} (n : Nat) (x : BitVec w) (a b : BitVec v) :
    BitVec (w + 1 + 2 * (n + 1)) :=
  compressArray _ (correctedUnsignedRows x (carrySaveDigit a b) (n + 1))

/-- **Source:** Russinoff, §9.3, Lemma 9.10.
**Statement:** Compression of the carry-save multiplier array gives the modular product.
**Proof:** Combine the specialized correction-array theorem with the compression equation.
**Formalization:** The result theorem needs the book's width bound for the redundant words. -/
theorem correctedMultiplyCarrySave_correct {w v : Nat} (n : Nat)
    (x : BitVec w) (a b : BitVec v) (padding : v ≤ 2 * n) :
    (correctedMultiplyCarrySave n x a b).toNat =
      (x.toNat * (a.toNat + b.toNat)) % 2 ^ (w + 1 + 2 * (n + 1)) := by
  rw [correctedMultiplyCarrySave, compressArray_correct, BitVec.toNat_ofNat]
  exact correctedCarrySaveRows_correct x a b padding

/-- **Source:** Russinoff, §9.5, Figure 9.5.
**Definition:** Generate and compress the corrected unsigned radix-8 array.
**Rationale:** Zero-extend the multiplier to whole groups before generating the corrected rows.
**Formalization:** Choose the group count by rounding up with room for a zero sign bit. -/
def correctedMultiplyUnsigned8 {w v : Nat} (n : Nat) (x : BitVec w) (y : BitVec v) :
    BitVec (w + 2 + 3 * (n + 1)) :=
  compressArray _ (correctedRadix8Rows x (radix8Digit (y.setWidth (3 * (n + 1)))) (n + 1))

/-- **Source:** Russinoff, §9.5, Lemma 9.16.
**Statement:** The compressed radix-8 array equals the exact unsigned product.
**Proof:** Apply the modular row identity, then use the spare sign bit and the output width to remove the remainder.
**Formalization:** Require the input to be narrower than the recoding group width. -/
theorem correctedMultiplyUnsigned8_correct {w v : Nat} (n : Nat) (x : BitVec w) (y : BitVec v)
    (padding : v < 3 * (n + 1)) :
    (correctedMultiplyUnsigned8 n x y).toNat = x.toNat * y.toNat := by
  rw [correctedMultiplyUnsigned8, compressArray_correct, BitVec.toNat_ofNat,
    correctedRadix8Rows_unsigned x y padding]
  apply Nat.mod_eq_of_lt
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (BitVec.toNat_lt_twoPow_of_le (by omega))
    (Nat.le_of_lt (BitVec.toNat_lt_twoPow_of_le (by omega))) (Nat.two_pow_pos _)

end FormalArithmetic.Mul
