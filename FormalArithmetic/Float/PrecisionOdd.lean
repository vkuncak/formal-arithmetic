import FormalArithmetic.Float.RationalOdd

/-!
# Odd intermediate rounding at significand precision

For fixed-point words the two spacings are known in advance.
Significand rounding introduces one more question. Could the first
rounding move the input across a power of two and change the grid that
the second rounding uses? At any fine precision above one, both edges
of the interval are even fine-grid indices. The odd operation preserves comparison with
both, including an input that lies exactly on the lower edge.

With two more significant bits than the target, the coarse spacing is
a multiple of four fine steps. Its representable numbers and its
midpoints are all even fine-grid indices. The rational grid theorem now
applies at the precisions computed from the actual input exponents.

## Why one extra bit can fail

Let $p=2$ and start with $x=4/3$. With only one extra significant
bit, odd rounding at precision three uses a $1/4$ grid and
gives $5/4$. This is a tie on the precision-two grid, so
nearest-even gives $1$. Direct rounding of $4/3$ gives $3/2$.
A precision-four intermediate uses spacing $1/8$, and the
same odd rule gives $11/8$. This stays above the midpoint.

In `roundPrecision_odd_exponent`, the powers of two bounding the
input binade are even fine-grid points. Preserving comparisons
with them fixes the exponent of the intermediate result.
`roundPrecision_odd_intermediate` applies
`roundGrid_odd_intermediate` to the actual second-stage spacing.
These are the roles of §6.4, Lemma 6.72, and §6.5, Lemma 6.92.

Boldo and Melquiond illustrate the false-midpoint problem in Figure 2
of their paper on round-to-odd. Section III develops the remedy and
the later sections apply it to summation and fused multiply-add.
[Emulation of a FMA and Correctly Rounded Sums](https://doi.org/10.1109/TC.2007.70819) · [Authors’ open PDF](https://guillaume.melquiond.fr/doc/08-tc.pdf)
-/

namespace FormalArithmetic.Float

private theorem scale_from_index (e : Int) (k : Nat) :
    (((2 ^ k : Nat) : Int) : Rat) * binaryScale e = binaryScale ((k : Int) + e) := by
  rw [binaryScale_add, Rat.intCast_natCast]
  simp [binaryScale, Rat.zpow_natCast]

private theorem expo_abs (x : Rat) (nx : x ≠ 0) : binaryExponent x.abs = binaryExponent x := by
  have pos := Rat.abs_pos_iff.mpr nx
  simp [binaryExponent, nx, Rat.ne_of_gt pos, Rat.abs_of_nonneg (Rat.le_of_lt pos)]

/-- **Source:** Russinoff, Chapter 6, §6.4, Lemma 6.72.
**Statement:** Odd rounding at a significand precision of at least two preserves the binary
exponent, for both signs and including zero.
**Proof:** Both bounds of a nonzero input's exponent interval are even fine-grid multiples.
Odd rounding preserves comparisons with these bounds, so exponent uniqueness gives the result.
**Formalization:** The lower endpoint comparison is inclusive and the upper one is strict.
Zero is treated using exact-grid rounding. -/
theorem roundPrecision_odd_exponent (x : Rat) (k : Nat) (hk : 2 ≤ k) :
    binaryExponent (roundPrecision .toOdd k x).value = binaryExponent x := by
  let e := binaryExponent x
  let fine := binaryScale (e+1-k)
  let y := (roundGrid .toOdd fine x).value
  have fPos : 0 < fine := binaryScale_pos _
  change binaryExponent y = e
  by_cases zero : x = 0
  · have value : y = x := by
      change (roundGrid .toOdd fine x).value = x
      have fixed := roundGrid_onGrid .toOdd fine (Rat.ne_of_gt fPos) 0
      simp only [Rat.intCast_zero, Rat.zero_mul] at fixed
      rw [zero, fixed]
    rw [value]
  · have idx (s : Nat) :
        ((2 * ((2^s : Nat) : Int) : Int) : Rat) * fine = binaryScale ((s+1 : Nat) + (e+1-k) : Int) := by
      have h : 2 * ((2^s : Nat) : Int) = (↑(2^(s+1) : Nat) : Int) := by
        rw [Nat.pow_succ', Int.natCast_mul]
        rfl
      rw [h]
      exact scale_from_index _ _
    have order (s : Nat) := (roundGrid_odd_preserves_even fine x fPos ((2^s : Nat) : Int)).1
    have lo := order (k-2)
    have hi := order (k-1)
    rw [idx, show (↑(k-2+1 : Nat) : Int) + (e+1-k) = e by omega] at lo
    rw [idx, show (↑(k-1+1 : Nat) : Int) + (e+1-k) = e+1 by omega] at hi
    obtain ⟨l, h⟩ := binaryExponent_bounds x zero
    have lower : binaryScale e ≤ y.abs := Rat.not_lt.mp (fun bad => Rat.not_lt.mpr l (lo.mpr bad))
    have upper : y.abs < binaryScale (e+1) := hi.mp h
    have yp : 0 < y.abs := Std.lt_of_lt_of_le (binaryScale_pos _) lower
    have nonzero := Rat.abs_pos_iff.mp yp
    exact (expo_abs y nonzero).symm.trans (exponent_of_interval yp lower upper)

/-- **Source:** Russinoff, Chapter 6, §6.5, Lemma 6.92.
**Statement:** Odd rounding an arbitrary rational at precision `k` before rounding to positive
precision `p` returns the same rounded value and inexact flag as direct rounding if `p+2 ≤ k`.
**Proof:** Odd rounding preserves the input exponent. The ratio of the two spacings is
`4 * 2^(k-p-2)`, so preservation of even fine-grid comparisons applies to the actual grids.
**Formalization:** Both signs, non-dyadic rationals and exact powers of two share the same
precision-parametric proof. The result holds for each implemented mode. -/
theorem roundPrecision_odd_intermediate (mode : RoundingMode) (x : Rat) (p k : Nat)
    (_hp : 0 < p) (depth : p+2 ≤ k) :
    roundPrecision mode p (roundPrecision .toOdd k x).value = roundPrecision mode p x := by
  let e := binaryExponent x
  let fine := binaryScale (e+1-k)
  let extra := k-p-2
  let factor : Int := (2 ^ extra : Nat)
  have pos : 0 < factor := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have spacing : binaryScale (e+1-p) = (4:Rat) * (factor:Rat) * fine := by
    have heq : e+1-p = (2 + (extra : Int)) + (e+1-k) := by dsimp [extra]; omega
    rw [heq, binaryScale_add, binaryScale_add]
    simp [factor, binaryScale, Rat.zpow_natCast, fine]
  have same := roundPrecision_odd_exponent x k (by omega)
  change roundGrid mode (binaryScale (binaryExponent (roundPrecision .toOdd k x).value + 1 - p)) _ = _
  rw [same]
  change roundGrid mode (binaryScale (e+1-p)) (roundGrid .toOdd fine x).value =
    roundGrid mode (binaryScale (e+1-p)) x
  rw [spacing]
  exact roundGrid_odd_intermediate mode fine x factor (binaryScale_pos _) pos

end FormalArithmetic.Float
