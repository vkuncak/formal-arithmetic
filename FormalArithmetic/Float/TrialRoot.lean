import Init.Data.Nat.Lemmas
import Init.Omega

/-!
# A rational square-root reference

How can a circuit tell whether it has found the first four bits of
$\sqrt{1/2}$? Squaring a proposed lower bound and its next grid neighbor
answers that question with two integer comparisons. The root itself can
be irrational. Both comparisons are exact.

To find those bits, write the normalized radicand as $a/b$ in $[1/4,1)$.
Let $t/2^n$ be the prefix found so far. On the finer grid the next prefix
has numerator $2t$ or $2t+1$. Try $2t+1$ and keep it if its square fits,
using cross multiplication to compare with $a/b$.

For $a/b=1/2$ and $n=4$, the prefix is $11$. Indeed,
$11^2\cdot2=242\le256<288=12^2\cdot2$. Thus $11/16$ is precisely the
four-place lower approximation. The bounding theorem also applies below
one quarter.

## How the next bit splits the interval

After $n$ bits, the square of $t/2^n$ fits and the square of
$(t+1)/2^n$ is too large. On the next grid the old interval
has numerators from $2t$ through $2t+2$. Only the odd candidate
$2t+1$ lies inside it. Accepting that candidate selects the
upper half, and rejecting it selects the lower half. Doubling
shifts the prefix left and opens the position for the next bit.

For the normalized radicand $4/9$, whose positive root is $2/3$,
start with prefix zero.

| New grid denominator | Odd candidate | Retained prefix in binary |
| --- | --- | --- |
| 2 | $1/2$ | `1` |
| 4 | $3/4$ | `10` |
| 8 | $5/8$ | `101` |
| 16 | $11/16$ | `1010` |

The second and fourth candidates have squares above $4/9$.
Each comparison can use integer products. `trialRoot`
implements §7.1, Definition 7.1. `trialRoot_bracket` proves
the two bounds of Lemma 7.4 for every bit count and every
radicand $0\le a/b<1$.

The digit-by-digit examples in Wikipedia’s overview show the same
trial-bit idea for integer square roots. The grid denominator here lets
the argument continue into the fractional bits.
[Square root algorithms](https://en.wikipedia.org/wiki/Square_root_algorithms)
-/

namespace FormalArithmetic.Float

/-- **Source:** Russinoff, Chapter 7, §7.1, Definition 7.1.
**Definition:** Compute the integer numerator of the trial-square binary root on the grid
of denominator `2 ^ digits` for a radicand `a / b`.
**Rationale:** A candidate bit is accepted exactly when the trial square is at most the input.
**Formalization:** Use unsigned integer numerators and positive denominators. Compare scaled
squares exactly using multiplication, including radicands whose denominator is not dyadic. -/
def trialRoot (a b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let even := 2 * trialRoot a b n
    let odd := even + 1
    if odd ^ 2 * b ≤ a * 4 ^ (n + 1) then odd else even

private theorem square_double (n : Nat) : (2 * n) ^ 2 = 4 * n ^ 2 := by
  rw [Nat.mul_pow]

/-- **Source:** Russinoff, Chapter 7, §7.1, Lemma 7.4.
**Statement:** The square of the trial prefix is at most the radicand, and increasing its
numerator by one produces a square strictly above the radicand.
**Proof:** Multiply the two previous bounding squares by four. The one new odd trial splits
their interval; its comparison chooses the child that contains the exact target.
**Formalization:** Cross-multiply by the denominator and by `4 ^ n` to express the root
bracket entirely in natural numbers. The assumption `a < b` also ensures `b` is positive. -/
theorem trialRoot_bracket (a b n : Nat) (bounded : a < b) :
    let t := trialRoot a b n
    t ^ 2 * b ≤ a * 4 ^ n ∧ a * 4 ^ n < (t + 1) ^ 2 * b := by
  induction n with
  | zero => simpa [trialRoot] using bounded
  | succ n ih =>
    let t := trialRoot a b n
    change t ^ 2 * b ≤ a * 4 ^ n ∧ a * 4 ^ n < (t + 1) ^ 2 * b at ih
    have step : a * 4 ^ (n + 1) = 4 * (a * 4 ^ n) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm]
    have lower : (2 * t) ^ 2 * b ≤ a * 4 ^ (n + 1) := by
      rw [square_double, Nat.mul_assoc, step]
      exact Nat.mul_le_mul_left 4 ih.1
    have upper : a * 4 ^ (n + 1) < (2 * t + 1 + 1) ^ 2 * b := by
      rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, square_double, Nat.mul_assoc, step]
      exact Nat.mul_lt_mul_of_pos_left ih.2 (by decide)
    simp only [trialRoot]
    change (if (2 * t + 1) ^ 2 * b ≤ a * 4 ^ (n + 1) then 2 * t + 1 else 2 * t) ^ 2 * b ≤ _
      ∧ _ < ((if (2 * t + 1) ^ 2 * b ≤ a * 4 ^ (n + 1) then 2 * t + 1 else 2 * t) + 1) ^ 2 * b
    split <;> omega

end FormalArithmetic.Float
