import FormalArithmetic.Mul.Booth

/-!
# Corrected signed radix-4 rows

Signed radix-4 multiplication selects a magnitude multiple of an
$n$-bit two's-complement word and keeps its low $n$ bits. For a negative
digit, the row complements those bits. A completion bit follows in
the next row. The row's signed value also depends on the sign of the
multiplicand. For a nonzero digit, that sign and the digit sign are
combined by XOR to obtain the second correction signal.

Each row places the complement of that signal next to a constant one
at its high end. A final extra row supplies the last completion bit
and a bias bit. With that row included, the mathematical sum exceeds
the signed product by one period of the output width.

## Two signs, two correction bits

Write $B=2^n$ for an $n$-bit multiplicand, $X$ for its signed value,
and $d_i$ for the radix-4 digit. Let $\sigma_i$ be the negative-digit
flag. Let $\tau_i$ be the XOR of that flag with the multiplicand's
sign bit when the digit is nonzero, and zero for a zero digit.
The narrow payload then has unsigned value

$$Xd_i+B\tau_i-\sigma_i.$$

For instance, the minimum four-bit signed input is $-8$. With digit
$-2$, the selected low bits for twice the encoded input are zero.
Complementing them gives 15. Both sign bits are set, so
$\tau_i=0$ and $\sigma_i=1$. This is exactly
$(-8)(-2)-1=15$. The pending completion bit supplies the missing
one at the row's weight.

`signedRowPayload` is the selector of §9.2, Lemma 9.2.
`correctedSignedRow` adds the two high bits of Figure 9.3, of
value $2B+B(1-\tau_i)$. This changes the bias to $3B$ independently
of the signs. The rows carry completion bits forward at the weight
of the preceding digit. `correctedSignedRows` adds the final row
with the outstanding completion bit and one additional $B$.
The full bias is then $B4^m$ for $m$ digit rows.
`correctedSignedRows_correct` proves the modular product identity
of Lemma 9.3.
-/

namespace FormalArithmetic.Mul

private def sigma (digit : Int) : Nat := if digit < 0 then 1 else 0

private def tau {w : Nat} (x : BitVec w) (digit : Int) : Nat :=
  if digit = 0 then 0 else (xor (decide (digit < 0)) x.msb).toNat

private theorem tau_bound {w : Nat} (x : BitVec w) (digit : Int) : tau x digit ≤ 1 := by
  unfold tau
  split
  · decide
  · exact Nat.le_of_lt_succ (Bool.toNat_lt _)

/-- **Source:** Russinoff, §9.2, Lemma 9.2.
**Definition:** Select the low bits of the magnitude multiple, complementing them for
a negative digit.
**Rationale:** The completion bit can be placed in a different row.
**Formalization:** The payload width is the multiplicand width. -/
def signedRowPayload {w : Nat} (x : BitVec w) (digit : Int) : BitVec w :=
  let magnitude := BitVec.ofNat w (x.toNat * digit.natAbs)
  if digit < 0 then ~~~magnitude else magnitude

private theorem signedMagnitude {w : Nat} (x : BitVec (w + 1)) (k : Nat)
    (nonzero : 0 < k) (bound : k ≤ 2) :
    ((BitVec.ofNat (w + 1) (x.toNat * k)).toNat : Int) =
      x.toInt * (k : Int) + 2 ^ (w + 1) * (x.msb.toNat : Int) := by
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · rw [Nat.mul_one, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.toInt_eq_msb_cond]
    cases x.msb <;> simp
  · cases sign : x.msb with
    | true =>
      have above := BitVec.msb_eq_true_iff_two_mul_ge.mp sign
      have below := x.isLt
      have subLe : 2 ^ (w + 1) ≤ x.toNat * 2 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_sub_mod subLe, Nat.mod_eq_of_lt (by omega),
        BitVec.toInt_eq_msb_cond, sign]
      rw [Int.natCast_sub subLe, Int.natCast_mul]
      simp only [↓reduceIte, Bool.toNat_true, Int.natCast_one, Int.mul_one]
      let bias : Nat := 2 ^ (w + 1)
      change (x.toNat : Int) * 2 - (bias : Int) = ((x.toNat : Int) - (bias : Int)) * 2 + (bias : Int)
      omega
    | false =>
      have below := BitVec.msb_eq_false_iff_two_mul_lt.mp sign
      simp [BitVec.toInt_eq_msb_cond, sign, Nat.mod_eq_of_lt (show x.toNat * 2 < 2 ^ (w + 1) by omega),
        Int.natCast_mul]

private theorem signedPayload_correct {w : Nat} (x : BitVec (w + 1)) (digit : Int)
    (range : -2 ≤ digit ∧ digit ≤ 2) :
    ((signedRowPayload x digit).toNat : Int) =
      x.toInt * digit + 2 ^ (w + 1) * (tau x digit : Int) - sigma digit := by
  by_cases zero : digit = 0
  · subst digit
    simp [signedRowPayload, tau, sigma]
  · have absPos : 0 < digit.natAbs := by
      by_cases neg : digit < 0
      · have := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt neg)
        omega
      · have := Int.ofNat_natAbs_of_nonneg (show 0 ≤ digit by omega)
        omega
    have absBound : digit.natAbs ≤ 2 := by
      by_cases neg : digit < 0
      · have := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt neg)
        omega
      · have := Int.ofNat_natAbs_of_nonneg (show 0 ≤ digit by omega)
        omega
    have magnitude := signedMagnitude x digit.natAbs absPos absBound
    by_cases neg : digit < 0
    · have fits := (BitVec.ofNat (w + 1) (x.toNat * digit.natAbs)).isLt
      have bias : 1 ≤ (2 : Nat) ^ (w + 1) := Nat.two_pow_pos _
      have fits' : (BitVec.ofNat (w + 1) (x.toNat * digit.natAbs)).toNat ≤ 2 ^ (w + 1) - 1 := by
        omega
      rw [signedRowPayload, ite_eq_left neg, BitVec.toNat_not, Int.natCast_sub fits',
        Int.natCast_sub bias, Int.natCast_pow, magnitude, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt neg)]
      simp only [tau, ite_eq_right zero, decide_eq_true neg, sigma, ite_eq_left neg]
      cases x.msb <;> simp <;> grind
    · simp only [signedRowPayload, ite_eq_right neg, magnitude,
        Int.ofNat_natAbs_of_nonneg (show 0 ≤ digit by omega), tau, ite_eq_right zero,
        decide_eq_false neg, sigma, Bool.false_xor, Int.natCast_zero, Int.sub_zero]

/-- **Source:** Russinoff, §9.2, Figure 9.3 and Lemma 9.3.
**Definition:** Form one radix-4 row with a high correction field and the previous completion bit.
**Rationale:** Bias-field subtraction replaces sign extension, and the previous row supplies its
low completion bit here.
**Formalization:** Return the row's natural value before adding the final correction row. -/
def correctedSignedRow {w : Nat} (x : BitVec (w + 1)) (digit : Nat → Int) : Nat → Nat
  | 0 => 2 ^ (w + 1 + 1) + 2 ^ (w + 1) * (1 - tau x (digit 0)) +
    (signedRowPayload x (digit 0)).toNat
  | i + 1 => 2 ^ (2 * (i + 1)) *
      (2 ^ (w + 1 + 1) + 2 ^ (w + 1) * (1 - tau x (digit (i + 1))) +
        (signedRowPayload x (digit (i + 1))).toNat) +
      2 ^ (2 * i) * sigma (digit i)

private def signedCoreRows {w : Nat} (x : BitVec (w + 1)) (digit : Nat → Int) : Nat → List Nat
  | 0 => []
  | n + 1 => correctedSignedRow x digit n :: signedCoreRows x digit n

/-- **Source:** Russinoff, §9.2, Figure 9.3 and Lemma 9.3.
**Definition:** List the signed rows, including the final completion and bias row.
**Rationale:** The extra row supplies the missing two bits of the correction.
**Formalization:** The highest digit index is `n`, so there are `n + 1` digit rows. -/
def correctedSignedRows {w : Nat} (x : BitVec (w + 1)) (digit : Nat → Int) (n : Nat) :
    List Nat :=
  (2 ^ (w + 1) + 2 ^ (2 * n) * sigma (digit n)) :: signedCoreRows x digit (n + 1)

/-!
The signed four-bit word `1011₂` represents $-5$. The multiplier 2
has radix-4 digits $-2,1$. The low row is 57 and the high row is 173.
The correction row contributes 16, so the total is
$57+173+16=246=2^8-10$. As an eight-bit two's-complement word, the
result represents $-10$.

```lean
import FormalArithmetic.Mul.SignedCorrectedRows

open FormalArithmetic.Mul
#eval correctedSignedRows (0b1011 : BitVec 4) (radix4Digit (2 : BitVec 4)) 1
```
-/

private theorem signedRowBody {w : Nat} (x : BitVec (w + 1)) (digit : Int)
    (range : -2 ≤ digit ∧ digit ≤ 2) :
    ((2 ^ (w + 1 + 1) + 2 ^ (w + 1) * (1 - tau x digit) +
      (signedRowPayload x digit).toNat : Nat) : Int) =
      2 ^ (w + 1) * 3 + x.toInt * digit - sigma digit := by
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_sub (tau_bound _ _),
    signedPayload_correct x digit range, Int.pow_succ]
  grind

private theorem signedCoreValue {w : Nat} (x : BitVec (w + 1)) (digit : Nat → Int) (n : Nat)
    (range : ∀ i, -2 ≤ digit i ∧ digit i ≤ 2) :
    ((signedCoreRows x digit (n + 1)).sum : Int) =
      x.toInt * weightedDigits 2 digit (n + 1) +
        2 ^ (w + 1 + 2 * (n + 1)) - 2 ^ (w + 1) - 2 ^ (2 * n) * (sigma (digit n) : Int) := by
  induction n with
  | zero =>
    simp only [signedCoreRows, List.sum_cons, List.sum_nil, Nat.add_zero, correctedSignedRow]
    rw [signedRowBody x (digit 0) (range 0)]
    simp only [weightedDigits, Int.pow_add]
    grind
  | succ n ih =>
    simp only [signedCoreRows, List.sum_cons, Int.natCast_add] at ih ⊢
    have hrow : (correctedSignedRow x digit (n + 1) : Int) =
        2 ^ (2 * (n + 1)) * (2 ^ (w + 1) * 3 + x.toInt * digit (n + 1) - sigma (digit (n + 1))) +
        2 ^ (2 * n) * (sigma (digit n) : Int) := by
      rw [correctedSignedRow, Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
        signedRowBody x (digit (n + 1)) (range (n + 1))]
      rfl
    rw [hrow, ih]
    simp only [weightedDigits, Nat.mul_succ, Int.pow_add]
    grind

/-- **Source:** Russinoff, §9.2, Lemma 9.3.
**Statement:** The corrected signed array gives the signed product modulo the output width.
**Proof:** Its total is the exact signed product plus one output period.
**Formalization:** Convert the raw sum and the signed product to words of the common width. -/
theorem correctedSignedRows_correct {w : Nat} (x : BitVec (w + 1)) (n : Nat)
    (y : BitVec (2 * (n + 1))) :
    BitVec.ofNat (w + 1 + 2 * (n + 1)) (correctedSignedRows x (radix4Digit y) n).sum =
      BitVec.ofInt (w + 1 + 2 * (n + 1)) (x.toInt * y.toInt) := by
  have core := signedCoreValue x (radix4Digit y) n (radix4_bounds y)
  have total : ((correctedSignedRows x (radix4Digit y) n).sum : Int) =
      x.toInt * y.toInt + 2 ^ (w + 1 + 2 * (n + 1)) := by
    simp only [correctedSignedRows, List.sum_cons, Int.natCast_add, Int.natCast_mul,
      Int.natCast_pow, core, radix4_correct]
    grind
  rw [← BitVec.ofInt_natCast, total, BitVec.ofInt_add]
  have zero : BitVec.ofInt (w + 1 + 2 * (n + 1)) (2 ^ (w + 1 + 2 * (n + 1))) = 0 := by
    change BitVec.ofInt _ ((2 ^ (w + 1 + 2 * (n + 1)) : Nat) : Int) = _
    rw [BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp
  simp [zero]

end FormalArithmetic.Mul
