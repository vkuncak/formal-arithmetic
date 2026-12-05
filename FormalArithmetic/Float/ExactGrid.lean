import Init.Data.Dyadic.Basic
import Init.Data.Rat.Lemmas
import Std.Tactic

/-!
# Rounding down to a binary grid

Suppose a register can store quarters, and the value to store is $-5/3$.
The neighboring marks on the number line are $-7/4$ and $-3/2$.
Rounding down selects $-7/4$, the mark farther from zero. An
arithmetic right shift of a signed integer follows the same rule. This choice of endpoint matters whenever a
later circuit compares the stored value with a threshold.

The marks form a binary grid of spacing $2^{-k}$. A positive $k$ counts
fractional bits, while a negative $k$ gives a spacing greater than one.
The same floor operation works at every scale and on exact fractions
such as $-5/3$. Scaling first leaves just one integer division to do.

```lean
import FormalArithmetic.Float.ExactGrid

#eval FormalArithmetic.Float.gridTruncate (-5 / 3) 2   -- -7/4
#eval FormalArithmetic.Float.gridTruncate (-5 / 3) (-2) -- -4
```

## Floor and ceiling choose integer endpoints

A floor tells you which unit interval contains the input. For $-13/4$
that interval runs from $-4$ to $-3$, giving floor $-4$ and ceiling $-3$
(Russinoff §1.1, Definitions 1.1 and 1.2). Shifting the integer
$-13$ right by two bits likewise gives $-4$. Both endpoints
equal the input when it is already an integer. Lean's `floor_ceil_bounds`
records which end of each unit interval is strict.
[Floor and ceiling functions on Wikipedia](https://en.wikipedia.org/wiki/Floor_and_ceiling_functions)

## Remainder measures the discarded part

For positive divisor $d$, split the input as $x=qd+r$ with integer
$q=\lfloor x/d\rfloor$. Then $qd$ is the last multiple of $d$ at or
below $x$, and $r$ measures how far beyond it the input falls. For
$x=-13$ and $d=4$, the split is $-13=(-4)\cdot 4+3$. The remainder
is $3$, exactly the unsigned value of the low two two's-complement bits,
`11`. Thus a power-of-two divisor separates a signed word into a
shifted high part and a low slice. Russinoff §1.2, Definition 1.3
supplies the split used in `floorRemainder`, and `floorRemainder_bounds`
gives $0\le r<d$. Chapter 2 makes the slice connection precise in
`FormalArithmetic.Word.intSlice_toNat`.

It is easy to get a different remainder from a programming language.
Truncating $-13/4$ toward zero gives quotient $-3$ and remainder $-1$.
Raymond Boute compares these division conventions and shows how the
choice affects shifts and digit extraction.
[The Euclidean Definition of the Functions div and mod](https://doi.org/10.1145/128861.128862) · [Open paper at Ghent University](https://biblio.ugent.be/publication/314490)

## Scale, take a floor, and restore the binary point

Suppose the input is the rational $a/b$ with $b>0$. The grid has spacing
$2^{-k}$, so measuring the input in grid steps gives $2^k a/b$.
For $k\ge 0$, shift the numerator by $k$ positions. For $k<0$, shift
the positive denominator by $-k$ positions. In either case take the
floor quotient and give it weight $2^{-k}$. For example, five thirds
at two fractional bits becomes a quotient of $20$ by $3$. The floor
is $6$, so the returned point is $6/4$. The gap to the input is $1/6$,
smaller than one grid step.

`gridTruncate_eq_floor` connects this calculation to Russinoff §1.3,
Definition 1.5. By Lemma 1.22 the returned point and its immediate
successor bracket the input, as stated by `gridTruncate_bounds`.
`gridTruncate_greatest` lets a later proof test any grid point against
the original input or the truncated result with the same answer. A
fixed-point register can use that fact to discard bits while preserving
comparisons against thresholds that lie on the retained grid.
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
