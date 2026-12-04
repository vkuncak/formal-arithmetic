import Init.Data.Nat.Lemmas
import Init.Omega

/-!
# A rational square-root reference

A normalized positive radicand lies between one quarter and one. Write
it as the ratio of integers $a/b$. A trial root is an integer prefix $t$
representing $t/2^n$ after $n$ binary digits. The next candidates
are $2t$ and $2t+1$ in units of the finer grid. Compare the square of
the odd candidate with the radicand by cross multiplication, then keep
the largest candidate whose square still fits. No square root is needed
to run or check this computation.

For $a/b=1/2$ and $n=4$, the prefix is $11$. Indeed,
$11^2\cdot2=242\le256<288=12^2\cdot2$. Thus $11/16$ is precisely the
four-place lower approximation. The bounding theorem also applies below
one quarter.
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
