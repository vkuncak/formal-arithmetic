import Init.Data.Dyadic.Basic
import Init.Data.Rat.Lemmas
import Std.Tactic

/-!
# Rounding down to a binary grid

A binary grid with $k$ fractional bits has spacing $2^{-k}$. Its index can be
negative, in which case the spacing exceeds one. The grid point below $-5/3$
at two fractional bits is $-7/4$. Rounding toward zero would give $-3/2$.

The algorithm shifts the numerator or denominator before a single integer
division. The contracts use exact rationals, including inputs whose
denominators have odd factors.

```lean
import FormalArithmetic.Float.ExactGrid

#eval FormalArithmetic.Float.gridTruncate (-5 / 3) 2   -- -7/4
#eval FormalArithmetic.Float.gridTruncate (-5 / 3) (-2) -- -4
```
-/

namespace FormalArithmetic.Float

/-- **Source:** Russinoff, Chapter 1, Def. 1.5.
**Definition:** A binary scale with a signed exponent.
**Rationale:** A negative exponent gives the reciprocal grid spacing.
**Formalization:** Use integer exponentiation in the bundled rational library. -/
def binaryScale (e : Int) : Rat := (2 : Rat) ^ e

/-- **Source:** Russinoff, Chapter 1, §1.3.
**Statement:** Every binary grid has positive spacing.
**Proof:** Two is positive, so all of its integer powers are positive.
**Formalization:** Apply the rational integer-power positivity theorem. -/
theorem binaryScale_pos (e : Int) : 0 < binaryScale e :=
  Rat.zpow_pos (by decide)

/-- **Source:** Russinoff, Chapter 1, §1.3.
**Statement:** Consecutive scalings add their exponents.
**Proof:** The product rule holds for negative exponents because the base is nonzero.
**Formalization:** Apply rational exponent addition at base two. -/
theorem binaryScale_add (a b : Int) :
    binaryScale (a + b) = binaryScale a * binaryScale b :=
  Rat.zpow_add (by decide) a b

/-- **Source:** Russinoff, Chapter 1, §1.1, Defs. 1.1–1.2.
**Statement:** Floor and ceiling bracket the input and each miss it by less than one.
**Proof:** Apply the floor lower bound and strict upper bound, then the corresponding ceiling bounds.
**Formalization:** Use the integer-valued floor and ceiling operations on Lean rationals. -/
theorem floor_ceil_bounds (x : Rat) :
    (x.floor : Rat) ≤ x ∧ x < ((x.floor + 1 : Int) : Rat) ∧ x ≤ (x.ceil : Rat) ∧ (x.ceil : Rat) < x + 1 :=
  ⟨Rat.floor_le x, Rat.lt_floor_add_one x, Rat.le_ceil, Rat.ceil_lt⟩

/-- **Source:** Russinoff, Chapter 1, §§1.1–1.2.
**Definition:** The floor quotient leaves an exact rational remainder.
**Rationale:** Subtract the largest integer multiple of a positive divisor that fits below the input.
**Formalization:** Compute the exact rational quotient and take its integer floor. -/
def floorRemainder (x d : Rat) : Rat := x - ((x / d).floor : Rat) * d

/-- **Source:** Russinoff, Chapter 1, §1.2.
**Statement:** A positive divisor bounds its remainder, including for negative inputs.
**Proof:** Multiply the two inequalities bracketing the quotient by the positive divisor, then subtract.
**Formalization:** Use ordered rational arithmetic after cancelling the divisor. -/
theorem floorRemainder_bounds (x d : Rat) (hd : 0 < d) :
    0 ≤ floorRemainder x d ∧ floorRemainder x d < d := by
  have hl := Rat.mul_le_mul_of_nonneg_right (Rat.floor_le (x / d)) (Rat.le_of_lt hd)
  have hu := (Rat.div_lt_iff hd).mp (Rat.lt_floor_add_one (x / d))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hd)] at hl
  rw [Rat.intCast_add, Rat.intCast_one, Rat.add_mul, Rat.one_mul] at hu
  unfold floorRemainder
  grind

/-- **Source:** Russinoff, Chapter 1, Def. 1.5.
**Definition:** Round downward at any signed number of fractional bits.
**Rationale:** Scaling the numerator or denominator gives an integer quotient at the requested grid.
**Formalization:** Convert with the bundled rational-to-dyadic operation and read its exact value. -/
def gridTruncate (x : Rat) (k : Int) : Rat := (x.toDyadic k).toRat

/-- **Source:** Russinoff, Chapter 1, Def. 1.5.
**Statement:** The shifted-integer implementation computes a scaled floor.
**Proof:** The bundled conversion shifts the numerator or denominator, then takes a floor quotient.
**Formalization:** Specialize the rational semantics of the dyadic conversion. -/
theorem gridTruncate_eq_floor (x : Rat) (k : Int) :
    gridTruncate x k = ((x * binaryScale k).floor : Rat) / binaryScale k :=
  Rat.toRat_toDyadic x k

/-- **Source:** Russinoff, Chapter 1, Lemma 1.22.
**Statement:** The input lies between the selected point and its successor.
**Proof:** Apply the two standard-library bounds on rational-to-dyadic conversion.
**Formalization:** Translate the dyadic unit into a rational power of two. -/
theorem gridTruncate_bounds (x : Rat) (k : Int) :
    gridTruncate x k ≤ x ∧ x < gridTruncate x k + binaryScale (-k) := by
  refine ⟨Rat.toRat_toDyadic_le, ?_⟩
  simpa [gridTruncate, binaryScale, Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
    using Rat.lt_toRat_toDyadic_add (x := x) (prec := k)

/-- **Source:** Russinoff, Chapter 1, §§1.1, 1.3.
**Statement:** The selected point is the greatest grid point at or below the input.
**Proof:** Scale the candidate inequality by a positive factor and use the defining comparison for floor.
**Formalization:** Quantify over every integer grid index, including negative indices. -/
theorem gridTruncate_greatest (x : Rat) (k m : Int) :
    ((m : Rat) / binaryScale k ≤ gridTruncate x k) ↔ ((m : Rat) / binaryScale k ≤ x) := by
  refine ⟨fun h => Rat.le_trans h (gridTruncate_bounds x k).1, fun h => ?_⟩
  have hp := binaryScale_pos k
  have hn := Rat.ne_of_gt hp
  have hx := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp)
  rw [Rat.div_mul_cancel hn] at hx
  apply Rat.le_of_mul_le_mul_right (c := binaryScale k) _ hp
  rw [gridTruncate_eq_floor, Rat.div_mul_cancel hn, Rat.div_mul_cancel hn]
  exact Rat.intCast_le_intCast.mpr (Rat.le_floor_iff.mpr hx)

end FormalArithmetic.Float
