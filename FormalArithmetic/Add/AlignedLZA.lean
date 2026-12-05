import Init.Data.BitVec.Lemmas
import Init.Omega

/-!
# Anticipating the leading one of an aligned difference

Two almost equal floating-point operands may cancel all their leading
bits. Once the magnitudes are aligned, their leading bits sometimes
reveal the order in advance. If the larger starts with one and the
smaller with zero, OR the low part of the larger operand with the
complement of the smaller operand’s low part. A zero mask signals a
difference of exactly one. Otherwise its highest set bit narrows the
leading position of the difference to two choices.

For example, for `x = 1001₂` and `y = 0110₂`, the prediction word is
`001₂` and the difference is `0011₂`. Here the predicted index is one
lower than the actual index.

## Start normalizing before subtraction finishes

If two nearby significands are subtracted, cancellation can leave
several zeroes at the high end. Normalization then shifts the
difference left and lowers its exponent by the same number of
places. Figure 8.13 in Russinoff shows how the near path can begin
finding this shift while the subtraction is still in progress.
In the adjacent-exponent case of Lemma 8.26, align the smaller
significand by shifting it right one place. The aligned inputs to this
predictor have high bits one and zero, respectively.

To see why an OR is sufficient, write the aligned operands as
$2^w+a$ and $b$, with $a,b$ restricted to $w$ bits. Set
$b'=2^w-1-b$. The exact difference is $a+b'+1$.
`alignedDifferencePredictor` replaces the addition with
$r=a\mathbin{\lor}b'$. Both $a$ and $b'$ are at most $r$,
and $r$ is at most their sum. If $r\ne 0$, the difference is
therefore between $r+1$ and $2r+1$. Its leading one is at the
predicted place or one place higher. If $r=0$, the exact difference
is one. `alignedDifferencePredictor_correct` records both cases.
For a nonzero mask, use `leadingZeroTree` to bracket the shift
and use the actual difference bit to select the final shift.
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
