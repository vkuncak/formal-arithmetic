import Init.Data.BitVec.Lemmas
import Init.Omega

/-!
# Anticipating the leading one of an aligned difference

When the larger operand starts with a one and the aligned smaller
operand starts with a zero, OR the lower part of the larger operand with
the complement of the smaller one's lower part. If the resulting word is
zero, the difference is exactly one. Otherwise its highest set bit gives
one of two possible positions for the leading one of the difference.

For example, for `x = 1001₂` and `y = 0110₂`, the prediction word is
`001₂` and the difference is `0011₂`. Here the predicted index is one
lower than the actual index.
-/

namespace FormalArithmetic.Add

/-- **Source:** Russinoff, Chapter 8, §8.3, Lemma 8.26.
**Definition:** OR the low bits of the larger word with the complement of the low bits
of the subtrahend after alignment.
**Rationale:** A high bit set in either term contributes to the size of the difference.
**Formalization:** Remove the most significant bit before applying the gates. -/
def alignedDifferencePredictor {w : Nat} (x y : BitVec (w + 1)) : BitVec w :=
  x.setWidth w ||| ~~~(y.setWidth w)

/-- **Source:** Russinoff, Chapter 8, §8.3, Lemma 8.26.
**Statement:** With high bits one and zero respectively, the predictor vanishes exactly for
a difference of one. Otherwise the true leading index equals the predicted index or its successor.
**Proof:** The difference is one plus the sum of the two low words fed to OR. Each is at most
their OR, and their OR is at most their sum. The two exponent inequalities follow.
**Formalization:** Only the high bits of the aligned words are constrained, which includes the
adjacent-exponent input case in the source. -/
theorem alignedDifferencePredictor_correct {w : Nat} (x y : BitVec (w + 1))
    (hx : x.msb = true) (hy : y.msb = false) :
    let predicted := (alignedDifferencePredictor x y).toNat
    let difference := x.toNat - y.toNat
    (predicted = 0 ↔ difference = 1) ∧
      (predicted ≠ 0 → predicted.log2 ≤ difference.log2 ∧
                       difference.log2 ≤ predicted.log2 + 1) := by
  let low := (x.setWidth w).toNat
  let inv := (~~~(y.setWidth w)).toNat
  let pred := low ||| inv
  let diff := x.toNat - y.toNat
  change (pred = 0 ↔ diff = 1) ∧
      (pred ≠ 0 → pred.log2 ≤ diff.log2 ∧ diff.log2 ≤ pred.log2 + 1)
  have xsplit := congrArg BitVec.toNat (BitVec.cons_msb_setWidth x)
  have ysplit := congrArg BitVec.toNat (BitVec.cons_msb_setWidth y)
  simp only [hx, hy, BitVec.toNat_cons', Nat.shiftLeft_eq, Bool.toNat_true, Bool.toNat_false,
    Nat.one_mul, Nat.zero_mul, Nat.zero_add] at xsplit ysplit
  have value : diff = low + inv + 1 := by
    dsimp only [diff, low, inv]
    rw [BitVec.toNat_not]
    have bound := (y.setWidth w).isLt
    omega
  have left : low ≤ pred := Nat.left_le_or
  have right : inv ≤ pred := Nat.right_le_or
  have sum : pred ≤ low + inv := Nat.or_le_add
  constructor
  · omega
  · intro nonzero
    have hd : diff ≠ 0 := by omega
    obtain ⟨lo, hi⟩ := (Nat.log2_eq_iff nonzero).mp rfl
    constructor
    · exact (Nat.le_log2 hd).mpr (by omega)
    · have bound : diff < 2 ^ ((pred.log2 + 1) + 1) := by
        rw [Nat.pow_succ]
        omega
      have := (Nat.log2_lt hd).mpr bound
      omega

end FormalArithmetic.Add
