import FormalArithmetic.Add.TrailingZero

/-!
# Anticipating a leading one with known operand order

Suppose a subtractor already knows which operand is larger. It can
predict the normalization shift while the adder forms the difference.
The adder receives the larger operand and the complement of the
smaller. When their sum reaches the carry threshold, set $A$ to the
complement of the propagate word and $2K$ to the shifted kill word.
The low sum is $D=A-2K$ with carry-in one and $D-1$ with carry-in zero.

The prediction is $A$ XOR $2K$. Its leading set bit identifies the
first different bit. At that column the larger word $A$ has a one. Both
words have identical bits above it. In the lower columns every kill bit
also occurs in $A$, which limits cancellation to one column. This
yields one bound for both choices of carry-in.

For two three-bit inputs of value six, the propagate word is zero and
the kill word is one. The predictor is five. The low sums are four and
five, both of which have their highest set bit at index two.

## Subtract through the adder

For a $w$-bit subtraction with known operand order, the adder
receives the minuend and the width-limited complement of the
subtrahend. The $w$-bit result is the low part of their sum plus
carry-in one. Lemma 8.27 in Russinoff treats sums at or above the
carry threshold $2^w$ even before the incoming bit is added.
Working from that threshold lets the same mask bound the
leading one for either incoming bit.

Consider the four-bit adder inputs `0100₂` and `1110₂`, for
example when subtracting 1 from 4. Their propagate word is
`1010₂`, and the kill word is `0001₂`. The complemented
propagate `0101₂` and the shifted kill `0010₂` first differ at
index 2, giving the mask `0111₂`. The low result is `0010₂`
with carry-in zero or `0011₂` with carry-in one. Their leading
one is at index 1, the allowed one-place correction. The contract
`orderedSumPredictor_correct` gives this direction of error.
When the two inputs sum to the threshold exactly, it reports the
special mask of one. The two low results there are zero and one.
-/

namespace FormalArithmetic.Add

private theorem xor_vanish {x y : Nat} (h : x ^^^ y = 0) : x = y := by
  have := congrArg (fun t : Nat => x ^^^ t) h
  simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using this.symm

private theorem firstMismatch {a b : Nat} (ha : b < a) :
    let j := (a ^^^ b).log2
    let p := 2 ^ j
    (a - b + b % p = p + a % p) ∧ a.testBit j = true := by
  let j := (a ^^^ b).log2
  let p := 2 ^ j
  have diff : a ^^^ b ≠ 0 := fun h => (Nat.ne_of_gt ha) (xor_vanish h)
  obtain ⟨lo, hi⟩ := (Nat.log2_eq_iff diff).mp rfl
  change p ≤ a ^^^ b at lo
  change a ^^^ b < 2 ^ (j + 1) at hi
  have common : a / p / 2 = b / p / 2 := by
    have hz := Nat.div_eq_of_lt hi
    rw [Nat.xor_div_two_pow] at hz
    simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ, p] using xor_vanish hz
  have unequal : a / p ≠ b / p := by
    intro h
    have nonzero := (Nat.div_pos_iff.mpr ⟨Nat.two_pow_pos j, lo⟩)
    change 0 < (a ^^^ b) / 2 ^ j at nonzero
    rw [Nat.xor_div_two_pow] at nonzero
    change 0 < a / p ^^^ b / p at nonzero
    rw [h, Nat.xor_self] at nonzero
    omega
  have order : b / p ≤ a / p := Nat.div_le_div_right (by omega)
  have step : a / p = b / p + 1 := by omega
  have weighted := congrArg (· * p) step
  simp only [Nat.add_mul, Nat.one_mul] at weighted
  have ax := Nat.mod_add_div' a p
  have bx := Nat.mod_add_div' b p
  constructor
  · change a - b + b % p = p + a % p
    omega
  · change a.testBit j = true
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    change a / p % 2 = 1
    omega

/-- **Source:** Russinoff, Chapter 8, §8.3, highest differing bit used by the predictors.
**Statement:** The larger unsigned integer has a one at its highest mismatch with the smaller.
**Proof:** Divide at the mismatching bit. The quotients have equal halves but differ by one,
so the larger quotient is odd.
**Formalization:** The binary logarithm of the XOR locates the mismatch for arbitrary naturals. -/
theorem largerBitAtMismatch {a b : Nat} (h : b < a) :
    a.testBit (a ^^^ b).log2 = true :=
  (firstMismatch h).2

private theorem mismatchBounds (a k : Nat) (greater : 2 * k < a)
    (included : k &&& a = k) :
    let j := (a ^^^ (2 * k)).log2
    let d := a - 2 * k
    d < 2 ^ (j + 1) ∧ (0 < j → 2 ^ (j - 1) < d) := by
  let j := (a ^^^ (2 * k)).log2
  let p := 2 ^ j
  have eqn := (firstMismatch greater).1
  change a - 2 * k + (2 * k) % p = p + a % p at eqn
  have low := Nat.mod_lt a (Nat.two_pow_pos j)
  change a % p < p at low
  change a - 2 * k < 2 ^ (j + 1) ∧ _
  constructor
  · rw [Nat.pow_succ]
    change a - 2 * k < p * 2
    omega
  · intro positive
    let half := 2 ^ (j - 1)
    have twice : p = 2 * half := by
      change 2 ^ j = 2 * 2 ^ (j - 1)
      calc
        _ = 2 ^ ((j - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = _ := Nat.pow_succ' ..
    have trunc := congrArg (· % p) included
    change (k &&& a) % 2 ^ j = k % p at trunc
    rw [Nat.and_mod_two_pow] at trunc
    have subset : k % p ≤ a % p := by
      rw [← trunc]
      exact Nat.and_le_right
    have lowK : k % half ≤ k % p := by
      have h := Nat.mod_le (k % p) half
      rw [Nat.mod_mod_of_dvd k (show half ∣ p from ⟨2, by rw [twice, Nat.mul_comm]⟩)] at h
      exact h
    have upper := Nat.mod_lt k (Nat.two_pow_pos (j - 1))
    change k % half < half at upper
    have modShift : (2 * k) % p = 2 * (k % half) := by rw [twice, Nat.mul_mod_mul_left]
    change half < a - 2 * k
    omega

/-- **Source:** Russinoff, Chapter 8, §8.3, Lemma 8.27.
**Definition:** Predict the high one using the complemented XOR of the propagate and shifted
kill vectors.
**Rationale:** A kill occurs precisely where both operands are zero.
**Formalization:** Use a width-limited complement and a one-place shift at the datapath width. -/
def orderedSumPredictor {w : Nat} (x y : BitVec w) : BitVec w :=
  ~~~((x ^^^ y) ^^^ ((~~~(x ||| y)) <<< 1))

/-- **Source:** Russinoff, Chapter 8, §8.3, Lemma 8.27 and the propagate/kill decomposition.
**Statement:** Above or at the carry threshold the low sum with carry-in one is the complement of
propagate minus the shifted kill. The ordered predictor marks every bit where those terms differ.
**Proof:** The two operands plus propagate equal twice their OR. Taking the appropriate
width-limited complements gives the sum equation and shows that shifting the kill fits.
**Formalization:** Use unsigned naturals for the identity so the subtraction cannot wrap. -/
theorem orderedSumPredictor_difference {w : Nat} (x y : BitVec w) (carry : 2 ^ w ≤ x.toNat + y.toNat) :
    let a := ~~~(x ^^^ y)
    let k := ~~~(x ||| y)
    let s := x.toNat + y.toNat - 2 ^ w
    a.toNat = 2 * k.toNat + (s + 1) ∧ (orderedSumPredictor x y).toNat = a.toNat ^^^ (2 * k.toNat) := by
  let a := ~~~(x ^^^ y)
  let k := ~~~(x ||| y)
  let s := x.toNat + y.toNat - 2 ^ w
  have expr : a.toNat = 2 * k.toNat + (s + 1) := by
    have sum := sum_add_xor x y
    have hor := (x ||| y).isLt
    have hxor := (x ^^^ y).isLt
    dsimp only [a, k, s]
    rw [BitVec.toNat_not, BitVec.toNat_not]
    omega
  refine ⟨expr, ?_⟩
  have small : k.toNat * 2 < 2 ^ w := by have := a.isLt; omega
  change (~~~((x ^^^ y) ^^^ (k <<< 1))).toNat = _
  rw [BitVec.not_xor_left, BitVec.toNat_xor, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.pow_one, Nat.mod_eq_of_lt small, Nat.mul_comm k.toNat 2]

/-- **Source:** Russinoff, Chapter 8, §8.3, Lemma 8.27.
**Statement:** At the carry threshold the prediction is one. Above it, the true leading index
of each low sum, with and without an incoming carry, equals the predicted index or one less.
**Proof:** Express the low sum with carry one as the difference between the complement of
propagate and the shifted kill. Split them at the highest differing bit, then bound the
remaining cancellation using inclusion of the kill bits in the complement of propagate.
**Formalization:** Subtract the carry threshold from the exact natural sum to obtain the low
result. The theorem also proves that the predictor is at least two in the strict case. -/
theorem orderedSumPredictor_correct {w : Nat} (x y : BitVec w)
    (carry : 2 ^ w ≤ x.toNat + y.toNat) :
    let s := x.toNat + y.toNat - 2 ^ w
    let pred := (orderedSumPredictor x y).toNat
    (s = 0 → pred = 1) ∧
    (0 < s → 2 ≤ pred ∧
      (pred.log2 - 1 ≤ s.log2 ∧ s.log2 ≤ pred.log2) ∧
      (pred.log2 - 1 ≤ (s + 1).log2 ∧ (s + 1).log2 ≤ pred.log2)) := by
  let a := ~~~(x ^^^ y)
  let k := ~~~(x ||| y)
  let s := x.toNat + y.toNat - 2 ^ w
  let pred := (orderedSumPredictor x y).toNat
  obtain ⟨expr, predExpr⟩ := orderedSumPredictor_difference x y carry
  change a.toNat = 2 * k.toNat + (s + 1) at expr
  change pred = a.toNat ^^^ (2 * k.toNat) at predExpr
  have greater : 2 * k.toNat < a.toNat := by omega
  have included : k &&& a = k := by
    ext i hi
    simp only [a, k, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_or, BitVec.getElem_xor]
    cases x[i] <;> cases y[i] <;> decide
  have pPositive : pred ≠ 0 := fun hz => Nat.ne_of_gt greater (xor_vanish (predExpr ▸ hz))
  have subset : k.toNat &&& a.toNat = k.toNat := congrArg BitVec.toNat included
  have bounds := mismatchBounds a.toNat k.toNat greater subset
  rw [← predExpr, show a.toNat - 2 * k.toNat = s + 1 by omega] at bounds
  change (s = 0 → pred = 1) ∧ (0 < s → _)
  constructor
  · intro hs
    have logZero : pred.log2 = 0 := by
      apply Classical.byContradiction
      intro h
      have b := bounds.2 (by omega)
      have pos := Nat.two_pow_pos (pred.log2 - 1)
      omega
    have small := (Nat.log2_lt pPositive).mp (by omega : pred.log2 < 1)
    omega
  · intro hs
    have high : 0 < pred.log2 := by
      apply Classical.byContradiction
      intro h
      have hz : pred.log2 = 0 := by omega
      have := bounds.1
      rw [hz] at this
      omega
    have lower := bounds.2 high
    have ls : pred.log2 - 1 ≤ s.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    have ls' : pred.log2 - 1 ≤ (s + 1).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    have us := (Nat.log2_lt (by omega : s ≠ 0)).mpr (Nat.lt_trans (Nat.lt_succ_self _) bounds.1)
    have us' := (Nat.log2_lt (by omega : s + 1 ≠ 0)).mpr bounds.1
    have two : 2 ≤ pred := (Nat.le_log2 pPositive).mp (show 1 ≤ pred.log2 from high)
    exact ⟨two, ⟨ls, Nat.le_of_lt_succ us⟩, ls', Nat.le_of_lt_succ us'⟩

end FormalArithmetic.Add
