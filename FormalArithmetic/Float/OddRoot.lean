import FormalArithmetic.Float.TrialRoot
import Init.Data.Nat.Compare

/-!
# Odd-rounded square root on a binary grid

Suppose the truncated root is $5/8$. That prefix alone cannot tell a
rounding unit whether the root equals $5/8$ or lies just above it.
One extra bit distinguishes those cases. Double the coarse numerator
to express it on the finer grid. Keep that even numerator for an exact
square, and set its low bit whenever there is a remainder.

For $1/2$, the three-place truncated root is $5/8$ and its square is
strictly smaller than $1/2$. The four-place odd root is therefore
$11/16$. For $1/4$ the coarse root $4/8$ is exact, so the fine root
is $8/16$. These two outcomes retain the information needed to compare
the root with any number on the coarser grid.

## Recording the final square comparison

Setting the low bit records that the exact root lies above the
coarse prefix. The resulting value lies between that prefix and
the next coarse grid point. It can fall on either side of the
exact root. For radicand $2/5$, the three-place coarse prefix is
$5/8$ and its square is below $2/5$. The odd bit selects
$11/16$, whose square is above $2/5$. Both approximations
are below the next coarse point $3/4$.

`oddRoot` computes the numerator in §7.2, Definition 7.2.
`oddRoot_compare` proves the three-way comparison of Lemma 7.12.
At a candidate equal to the coarse prefix, the extra bit
distinguishes exact squares from inexact ones. The truncated
bracket resolves candidates farther away.

Boldo and Melquiond explain how an odd low bit can preserve the
information needed by a second rounding. Their examples concern sums
and fused multiply-add. Here the square comparison supplies the evidence
that sets the bit. [Emulation of a FMA and Correctly Rounded Sums](https://doi.org/10.1109/TC.2007.70819) ·
[Open paper](https://guillaume.melquiond.fr/doc/08-tc.pdf)
-/

namespace FormalArithmetic.Float

/-- **Source:** Russinoff, Chapter 7, §7.2, Definition 7.2.
**Definition:** Compute the odd root at precision `n+1` from the `n`-digit trial root.
**Rationale:** Preserve an exact coarse-grid result; otherwise set the finer low bit.
**Formalization:** Return the integer numerator over `2^(n+1)`, testing exactness by a
cross-multiplied square comparison at the coarser scale. -/
def oddRoot (a b n : Nat) : Nat :=
  let t := trialRoot a b n
  if t ^ 2 * b < a * 4 ^ n then 2 * t + 1 else 2 * t

/-- **Source:** Russinoff, Chapter 7, §7.2, Lemma 7.12 (square-comparison property).
**Statement:** Comparing any coarse-grid candidate `q / 2^n` to the odd root gives the same
three-way ordering as comparing its square to the radicand.
**Proof:** Candidates below the trial prefix have smaller squares. Those beyond it reach the
strict upper bracket. For the prefix itself the odd bit records exactly the remaining strict case.
**Formalization:** Doubling `q` puts the candidate and odd-root numerators on the same grid.
The square on the left is compared by cross multiplication and includes the equality case. -/
theorem oddRoot_compare (a b n q : Nat) (bounded : a < b) :
    compare (q ^ 2 * b) (a * 4 ^ n) = compare (2 * q) (oddRoot a b n) := by
  let t := trialRoot a b n
  have bracket := trialRoot_bracket a b n bounded
  change t ^ 2 * b ≤ a * 4 ^ n ∧ a * 4 ^ n < (t + 1) ^ 2 * b at bracket
  have expr : oddRoot a b n = (if t ^ 2 * b < a * 4 ^ n then 2 * t + 1 else 2 * t) := rfl
  have within : 2 * t ≤ oddRoot a b n ∧ oddRoot a b n ≤ 2 * t + 1 := by
    rw [expr]
    split <;> omega
  rcases Nat.lt_trichotomy q t with below | same | above
  · have smaller := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (n := 2) below (by decide))
      (by omega : 0 < b)
    rw [Nat.compare_eq_lt.mpr (by omega), Nat.compare_eq_lt.mpr (by omega)]
  · rw [same, expr]
    split
    · rw [Nat.compare_eq_lt.mpr (by omega), Nat.compare_eq_lt.mpr (by omega)]
    · rw [Nat.compare_eq_eq.mpr (by omega), Nat.compare_eq_eq.mpr rfl]
  · have larger := Nat.mul_le_mul_right b (Nat.pow_le_pow_left (by omega : t + 1 ≤ q) 2)
    rw [Nat.compare_eq_gt.mpr (by omega), Nat.compare_eq_gt.mpr (by omega)]

end FormalArithmetic.Float
