import FormalArithmetic.Mul.Recoding

/-!
# Corrected unsigned radix-4 rows

A negative Booth digit asks the array to subtract a shifted multiple.
Sign-extending every such row would fill the high columns with repeated
copies of a sign bit. A short correction field gives the same sum at
the output width. For a $w$-bit multiplicand the magnitude of a radix-4
multiple fits in $w+1$ bits. Complement these bits for a negative digit
and place the one that completes the negation in the following row.

The first row has a different correction field. Its three bits account
for an extra $2^{w+1}$ that balances the sum of the correction fields
in the remaining rows. With a nonnegative final digit, the sum of the
rows exceeds the product by exactly one period of the output width.

## Why the correction bits are placed there

In the unsigned layouts of Figures 9.4 and 9.5, take $r$ to be the
radix and $B$ to be the first place above the narrow payload.
For digit $d_i$, let $\sigma_i$ be 1 when the digit is negative.
If the selected magnitude is $X|d_i|$, its complemented payload for
a negative digit is $B-1-X|d_i|$. A complete two's-complement negation
would add one at the same weight $r^i$. The layout places that bit
in the next row and adds a high field containing $B(1-\sigma_i)$.
Together with the payload, this field gives $Xd_i+B-\sigma_i$
before shifting, so the completion bit exactly cancels the residual
$-\sigma_i$.

The rest of the high field makes the bias independent of the digit.
For $m$ rows the first row has fixed bias $Br$ and later rows have
bias $B(r-1)r^i$. They sum to $Br^m$, which is one period of the
array width. The top digit condition ensures that there is no pending
completion bit above the last row. This is the invariant behind
`correctedUnsignedRows_correct` (Lemma 9.5) and
`correctedRadix8Rows_correct` (Lemma 9.16). The two radix-4
instantiations `correctedCarrySaveRows_correct` and
`correctedStaticRows_correct` use the same invariant with the
recoders of §9.3 and §9.4.
-/

namespace FormalArithmetic.Mul

private def negativeFlag (digit : Int) : Nat := if digit < 0 then 1 else 0

private theorem negativeFlag_bound (digit : Int) : negativeFlag digit ≤ 1 := by
  unfold negativeFlag
  split <;> decide

private def rowPayload {w : Nat} (extra : Nat) (x : BitVec w) (digit : Int) : BitVec (w + extra) :=
  let magnitude := BitVec.ofNat (w + extra) (x.toNat * digit.natAbs)
  if digit < 0 then ~~~magnitude else magnitude

private theorem abs_le {d : Int} {bound : Nat} (range : -(bound : Int) ≤ d ∧ d ≤ bound) :
    d.natAbs ≤ bound := by
  by_cases neg : d < 0
  · have := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt neg)
    omega
  · have := Int.ofNat_natAbs_of_nonneg (show 0 ≤ d by omega)
    omega

private theorem rowPayload_correct {w : Nat} (extra : Nat) (x : BitVec w) (digit : Int)
    (bound : digit.natAbs ≤ 2 ^ extra) :
    ((rowPayload extra x digit).toNat : Int) + negativeFlag digit -
      2 ^ (w + extra) * (negativeFlag digit : Int) = (x.toNat : Int) * digit := by
  have fits : x.toNat * digit.natAbs < 2 ^ (w + extra) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le x.isLt bound (Nat.two_pow_pos _)
  by_cases neg : digit < 0
  · have fits' : x.toNat * digit.natAbs ≤ 2 ^ (w + extra) - 1 := by omega
    have bias : 1 ≤ (2 : Nat) ^ (w + extra) := Nat.two_pow_pos _
    simp only [rowPayload, negativeFlag, ite_eq_left neg, BitVec.toNat_not, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt fits, Int.natCast_sub fits', Int.natCast_sub bias, Int.natCast_pow,
      Int.natCast_mul, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt neg)]
    grind
  · simp [rowPayload, negativeFlag, neg, Nat.mod_eq_of_lt fits, Int.natCast_mul,
      Int.ofNat_natAbs_of_nonneg (show 0 ≤ digit by omega)]

private def correctedRow {w : Nat} (step extra : Nat) (x : BitVec w) (digit : Nat → Int) : Nat → Nat
  | 0 =>
    let flag := negativeFlag (digit 0)
    let bias := 2 ^ (w + extra)
    let radix := 2 ^ step
    bias * radix * (1 - flag) + bias * (radix - 1) * flag + (rowPayload extra x (digit 0)).toNat
  | i + 1 =>
    let flag := negativeFlag (digit (i + 1))
    let bias := 2 ^ (w + extra)
    let radix := 2 ^ step
    2 ^ (step * (i + 1)) *
      (bias * (radix - 2) + bias * (1 - flag) + (rowPayload extra x (digit (i + 1))).toNat) +
      2 ^ (step * i) * negativeFlag (digit i)

private def correctedRows {w : Nat} (step extra : Nat) (x : BitVec w) (digit : Nat → Int) :
    Nat → List Nat
  | 0 => []
  | n + 1 => correctedRow step extra x digit n :: correctedRows step extra x digit n

/-- **Source:** Russinoff, §9.2, Figure 9.4 and Lemma 9.5.
**Definition:** Form the corrected array row at the given radix-4 position.
**Rationale:** The first row absorbs the extra bias. Each later row inserts the preceding
digit's completion bit.
**Formalization:** A natural number specifies the bits placed at each weight. -/
def correctedUnsignedRow {w : Nat} (x : BitVec w) (digit : Nat → Int) (i : Nat) : Nat :=
  correctedRow 2 1 x digit i

/-- **Source:** Russinoff, §9.2, Figure 9.4.
**Definition:** List the first `n` corrected rows, starting with the highest row.
**Rationale:** Later compression may combine rows in any order.
**Formalization:** Argument `digit` can supply ordinary Booth, carry-save, or static digits. -/
def correctedUnsignedRows {w : Nat} (x : BitVec w) (digit : Nat → Int) (n : Nat) : List Nat :=
  correctedRows 2 1 x digit n

/-!
## Reading a two-row array

Take multiplicand 5 at width 3 and the radix-4 digits $-1,2$, which
represent the multiplier 7. The low row complements 5 in four bits,
giving 10, and adds $32+16$ from its correction field. The high row
selects 10 and adds its correction fields and the low row's completion
bit, giving $4(32+16+10)+1=233$. The sum of both rows is
$58+233=291=35+2^8$. Keeping eight bits gives the product $5\cdot7=35$.

```lean
import FormalArithmetic.Mul.CorrectedRows

open FormalArithmetic.Mul
#eval correctedUnsignedRows (5 : BitVec 3) (staticDigit (7 : BitVec 4)) 2
#eval (correctedUnsignedRows (5 : BitVec 3) (staticDigit (7 : BitVec 4)) 2).sum % 256
```
-/

private theorem rowZero_correct {w : Nat} (step extra : Nat) (x : BitVec w) (digit : Nat → Int)
    (bound : (digit 0).natAbs ≤ 2 ^ extra) :
    (correctedRow step extra x digit 0 : Int) =
      2 ^ (w + extra) * 2 ^ step + (x.toNat : Int) * digit 0 - negativeFlag (digit 0) := by
  have payload := rowPayload_correct extra x (digit 0) bound
  simp only [correctedRow, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
    Int.natCast_sub (negativeFlag_bound _), Int.natCast_sub (Nat.two_pow_pos step)]
  grind

private theorem rowSucc_correct {w : Nat} (step extra : Nat) (x : BitVec w) (digit : Nat → Int)
    (i : Nat) (radix : 2 ≤ 2 ^ step) (bound : (digit (i + 1)).natAbs ≤ 2 ^ extra) :
    (correctedRow step extra x digit (i + 1) : Int) =
      2 ^ (step * (i + 1)) *
        (2 ^ (w + extra) * (2 ^ step - 1) +
          (x.toNat : Int) * digit (i + 1) - negativeFlag (digit (i + 1))) +
      2 ^ (step * i) * (negativeFlag (digit i) : Int) := by
  have payload := rowPayload_correct extra x (digit (i + 1)) bound
  simp only [correctedRow, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
    Int.natCast_sub (negativeFlag_bound _), Int.natCast_sub radix]
  apply congrArg (fun part : Int => 2 ^ (step * (i + 1)) * part +
    2 ^ (step * i) * (negativeFlag (digit i) : Int))
  grind

private theorem correctedRows_value {w : Nat} (step extra : Nat) (x : BitVec w)
    (digit : Nat → Int) (n : Nat) (radix : 2 ≤ 2 ^ step) (bound : ∀ i, (digit i).natAbs ≤ 2 ^ extra) :
    ((correctedRows step extra x digit (n + 1)).sum : Int) =
      (x.toNat : Int) * weightedDigits step digit (n + 1) +
      2 ^ (w + extra + step * (n + 1)) - 2 ^ (step * n) * (negativeFlag (digit n) : Int) := by
  induction n with
  | zero =>
    simp only [correctedRows, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [rowZero_correct step extra x digit (bound 0)]
    simp [weightedDigits, Int.pow_add, Int.add_comm]
  | succ n ih =>
    simp only [correctedRows, List.sum_cons, Int.natCast_add] at ih ⊢
    rw [rowSucc_correct step extra x digit n radix (bound (n + 1)), ih]
    simp only [weightedDigits, Nat.mul_succ, Int.pow_add]
    grind

private theorem correctedRows_mod {w n : Nat} (step extra : Nat) (x : BitVec w)
    (digit : Nat → Int) (y : Nat) (radix : 2 ≤ 2 ^ step)
    (bound : ∀ i, (digit i).natAbs ≤ 2 ^ extra)
    (value : weightedDigits step digit (n + 1) = (y : Int)) (top : 0 ≤ digit n) :
    (correctedRows step extra x digit (n + 1)).sum % 2 ^ (w + extra + step * (n + 1)) =
      x.toNat * y % 2 ^ (w + extra + step * (n + 1)) := by
  have hs := correctedRows_value step extra x digit n radix bound
  simp only [value, negativeFlag, ite_eq_right (Int.not_lt.mpr top), Int.natCast_zero, Int.mul_zero,
    Int.sub_zero, ← Int.natCast_mul] at hs
  change (_ : Int) = ((x.toNat * y + 2 ^ (w + extra + step * (n + 1)) : Nat) : Int) at hs
  rw [Int.ofNat_inj.mp hs, Nat.add_mod_right]

/-- **Source:** Russinoff, §9.2, Lemma 9.5, §9.3, Lemma 9.10, and §9.4, Lemma 9.14.
**Statement:** The corrected array represents the exact unsigned product modulo its width.
**Proof:** The accumulated correction is one output period because the last digit
has no completion bit.
**Formalization:** The digits must reconstruct the multiplier, lie in the radix-4 range,
and have a nonnegative highest digit. -/
theorem correctedUnsignedRows_correct {w n : Nat} (x : BitVec w) (digit : Nat → Int) (y : Nat)
    (range : ∀ i, -2 ≤ digit i ∧ digit i ≤ 2)
    (value : weightedDigits 2 digit (n + 1) = (y : Int))
    (top : 0 ≤ digit n) :
    (correctedUnsignedRows x digit (n + 1)).sum % 2 ^ (w + 1 + 2 * (n + 1)) =
      x.toNat * y % 2 ^ (w + 1 + 2 * (n + 1)) :=
  correctedRows_mod 2 1 x digit y (by decide) (fun i => abs_le (range i)) value top

/-- **Source:** Russinoff, §9.3, Lemma 9.10.
**Statement:** The corrected rows can multiply by a carry-save sum without a preliminary
carry-propagate addition.
**Proof:** The recoding gives the weighted sum and a nonnegative top digit.
**Formalization:** Use one extra digit above the supplied operand words. -/
theorem correctedCarrySaveRows_correct {w v n : Nat} (x : BitVec w) (a b : BitVec v)
    (padding : v ≤ 2 * n) :
    (correctedUnsignedRows x (carrySaveDigit a b) (n + 1)).sum % 2 ^ (w + 1 + 2 * (n + 1)) =
      x.toNat * (a.toNat + b.toNat) % 2 ^ (w + 1 + 2 * (n + 1)) :=
  correctedUnsignedRows_correct x _ _ (carrySaveDigit_bounds a b)
    (by simpa only [Int.natCast_add] using carrySave_digits_correct a b padding)
    (carrySaveDigit_top_nonneg a b padding)

/-- **Source:** Russinoff, §9.4, Lemma 9.14.
**Statement:** Corrected rows driven by the packed static codes give the same modular product.
**Proof:** Each stored code decodes in range. The static bound ensures reconstruction
and a nonnegative top digit.
**Formalization:** Read the two-bit slices of `staticCodeWord` to model a stored multiplier. -/
theorem correctedStaticRows_correct {w v n : Nat} (x : BitVec w) (y : BitVec v)
    (bounded : y.toNat ≤ staticLimit (n + 1)) :
    let digit := fun i => decodeStaticCode ((staticCodeWord y (n + 1)).extractLsb' (2 * i) 2)
    (correctedUnsignedRows x digit (n + 1)).sum % 2 ^ (w + 1 + 2 * (n + 1)) =
      x.toNat * y.toNat % 2 ^ (w + 1 + 2 * (n + 1)) := by
  refine correctedUnsignedRows_correct x _ y.toNat ?_ (staticCodeWord_correct y bounded) ?_
  · intro i
    have bound := staticCode_bounds ((staticCodeWord y (n + 1)).extractLsb' (2 * i) 2)
    omega
  · rw [staticCodeWord_slice y (Nat.lt_succ_self n)]
    exact staticDigit_top_nonneg y bounded

/-!
## Radix-8 rows

At radix 8, move each new digit three columns to the left and allow
two additional bits for its payload. The first correction field
contains a complemented sign followed by three copies of the sign.
The later rows begin with two ones and the complemented sign, and
place the previous digit's completion bit in its previous column.
The same telescoping bias accounts for one output period.

For example, the multiplier 5 has digits $-3,1$. With multiplicand 5
at width 3, the radix-8 rows are 240 and 1833. Their sum is
$2073=2^{11}+25$.

```lean
import FormalArithmetic.Mul.CorrectedRows

open FormalArithmetic.Mul
#eval correctedRadix8Rows (5 : BitVec 3) (radix8Digit (5 : BitVec 6)) 2
```
-/

/-- **Source:** Russinoff, §9.5, Figure 9.5 and Lemma 9.16.
**Definition:** List the unsigned corrected radix-8 rows, starting with the highest.
**Rationale:** Three-bit spacing and two extra payload bits accommodate digits up to magnitude 4.
**Formalization:** Instantiate the shared correction circuit with step 3 and extra width 2. -/
def correctedRadix8Rows {w : Nat} (x : BitVec w) (digit : Nat → Int) (n : Nat) : List Nat :=
  correctedRows 3 2 x digit n

/-- **Source:** Russinoff, §9.5, Lemma 9.16.
**Statement:** The sum of the radix-8 rows agrees with the product modulo the array width.
**Proof:** Apply the shared bias and completion-bit invariant.
**Formalization:** Use radix-8 digit bounds and require a nonnegative highest digit. -/
theorem correctedRadix8Rows_correct {w n : Nat} (x : BitVec w) (digit : Nat → Int) (y : Nat)
    (range : ∀ i, -4 ≤ digit i ∧ digit i ≤ 4)
    (value : weightedDigits 3 digit (n + 1) = (y : Int))
    (top : 0 ≤ digit n) :
    (correctedRadix8Rows x digit (n + 1)).sum % 2 ^ (w + 2 + 3 * (n + 1)) =
      x.toNat * y % 2 ^ (w + 2 + 3 * (n + 1)) :=
  correctedRows_mod 3 2 x digit y (by decide) (fun i => abs_le (range i)) value top

private theorem radix8Top {v : Nat} (y : BitVec v) (n : Nat) (padding : v < 3 * (n + 1)) :
    0 ≤ radix8Digit (y.setWidth (3 * (n + 1))) n := by
  let wide := y.setWidth (3 * (n + 1))
  have highZero : wide.getLsbD (3 * n + 2) = false := by
    simp [wide, BitVec.getLsbD_of_ge, show v ≤ 3 * n + 2 by omega]
  change 0 ≤ radix8Digit wide n
  cases n with
  | zero =>
    change 0 ≤ 0 + ((wide.getLsbD 0).toNat : Int) + 2 * (wide.getLsbD 1).toNat -
      4 * (wide.getLsbD 2).toNat
    rw [show wide.getLsbD 2 = false from highZero, Bool.toNat_false]
    omega
  | succ n =>
    change 0 ≤ ((wide.getLsbD (3 * n + 2)).toNat : Int) + (wide.getLsbD (3 * (n + 1))).toNat +
      2 * (wide.getLsbD (3 * (n + 1) + 1)).toNat - 4 * (wide.getLsbD (3 * (n + 1) + 2)).toNat
    rw [highZero, Bool.toNat_false]
    omega

/-- **Source:** Russinoff, §9.5, Lemmas 9.15–9.16.
**Statement:** The corrected radix-8 rows multiply by the unsigned multiplier with a spare sign bit.
**Proof:** Zero extension gives the weighted value and clears the negative term of the last digit.
**Formalization:** The multiplier width is strictly less than the total group width. -/
theorem correctedRadix8Rows_unsigned {w v n : Nat} (x : BitVec w) (y : BitVec v)
    (padding : v < 3 * (n + 1)) :
    (correctedRadix8Rows x (radix8Digit (y.setWidth (3 * (n + 1)))) (n + 1)).sum %
        2 ^ (w + 2 + 3 * (n + 1)) =
      x.toNat * y.toNat % 2 ^ (w + 2 + 3 * (n + 1)) :=
  correctedRadix8Rows_correct x _ y.toNat
    (radix8_bounds (y.setWidth (3 * (n + 1)))) (radix8_unsigned y padding) (radix8Top y n padding)

end FormalArithmetic.Mul
