import FormalArithmetic.Float.Normalization
import FormalArithmetic.Float.OddRoot

/-!
# Scaling a square-root reference to all positive rational inputs

A single root unit can serve very large and very small inputs because
multiplying the input by four simply doubles its positive root. To put
a positive $x$ in the trial unit’s range, take
$e=\lfloor\operatorname{expo}(x)/2\rfloor+1$ and divide $x$ by $2^{2e}$.
The normalized value lies in $[1/4,1)$. Multiply the computed root by
$2^e$ to restore the units. A normalized bit at position $-n$ then
contributes $2^{e-n}$.

For $x=2$, the exponent shift is one. The normalized input is $1/2$,
and the four-place odd root $11/16$ represents $11/8$ in the original
units. For $x=1/8$ the shift is negative; the normalized input is also
$1/2$, and the same four-place numerator represents $11/32$.

## Why normalization uses pairs of exponent bits

Scaling a radicand by a power of four scales its root by a
power of two, a change of bit weights. Write the input exponent
as either $2j$ or $2j+1$, where $j$ is the floor of half the
exponent. Subtracting twice the shift $j+1$ produces exponent
$-2$ or $-1$. The same root circuit handles both parities on
$[1/4,1)$. At the lower endpoint its exact result is $1/2$.

`rootShift` computes the shift and `rootNormalized_bounds`
certifies the interval of Lemma 7.13. `rootApprox` follows
Definition 7.3 and passes the normalized numerator and denominator
to `oddRoot`. Its argument `n` counts the bits before the odd
marker. The final approximation carries `n+1` bits with low-bit
weight $2^{e-n-1}$ in original units for shift $e$.
-/

namespace FormalArithmetic.Float

/-- **Source:** Russinoff, Chapter 7, §7.3, Definition 7.3.
**Definition:** Compute the signed exponent shift for square-root normalization.
**Rationale:** Successive pairs of radicand exponents share the same root scale.
**Formalization:** Integer Euclidean division by two implements mathematical floor for both signs. -/
def rootShift (x : Rat) : Int := binaryExponent x / 2 + 1

/-- **Source:** Russinoff, Chapter 7, §7.3, Definition 7.3.
**Definition:** Divide the radicand by the square of the root scale.
**Rationale:** This brings every positive rational input into the interval of the trial root.
**Formalization:** Square a positive `binaryScale` using exact rational multiplication. -/
def rootNormalized (x : Rat) : Rat :=
  let s := binaryScale (rootShift x)
  x / (s * s)

private theorem scale_neighbors (e : Int) : binaryScale e ≤ binaryScale (e+1) := by
  rw [binaryScale_add, show binaryScale 1 = 2 by decide +kernel]
  have := binaryScale_pos e
  grind

/-- **Source:** Russinoff, Chapter 7, §7.3, Lemma 7.13.
**Statement:** The normalized rational lies between one quarter inclusive and one exclusive.
**Proof:** The two possible input exponents are `2*e−2` and `2*e−1`. Either exponent binade
fits inside the interval from one quarter of the squared scale to the full squared scale.
**Formalization:** The two cases use integer division and positive binary scales. -/
theorem rootNormalized_bounds (x : Rat) (hx : 0 < x) :
    1 / 4 ≤ rootNormalized x ∧ rootNormalized x < 1 := by
  let e := rootShift x
  let E := binaryExponent x
  have hE : E = 2*e-2 ∨ E = 2*e-1 := by dsimp [e, rootShift, E]; omega
  obtain ⟨lo, hi⟩ := binaryExponent_bounds x (Rat.ne_of_gt hx)
  rw [Rat.abs_of_nonneg (Rat.le_of_lt hx)] at lo hi
  change binaryScale E ≤ x at lo
  change x < binaryScale (E+1) at hi
  have low : binaryScale (2*e-2) ≤ x := by
    rcases hE with h | h
    · simpa only [h] using lo
    · apply Rat.le_trans _ lo
      rw [h, show 2*e-1 = (2*e-2)+1 by omega]
      exact scale_neighbors _
  have high : x < binaryScale (2*e) := by
    rcases hE with h | h
    · apply Std.lt_of_lt_of_le hi
      simpa only [h, show 2*e-2+1+1 = 2*e by omega] using scale_neighbors (E+1)
    · simpa only [h, Int.sub_add_cancel] using hi
  let s := binaryScale e
  have prod : binaryScale (2*e) = s*s := by rw [show 2*e=e+e by omega, binaryScale_add]
  have quarter : s*s = binaryScale (2*e-2)*4 := by
    rw [← prod]
    calc
      binaryScale (2*e) = binaryScale ((2*e-2)+2) := by rw [Int.sub_add_cancel]
      _ = _ := by rw [binaryScale_add]; rfl
  have sp : 0 < s*s := Rat.mul_pos (binaryScale_pos e) (binaryScale_pos e)
  change _ ≤ x / (s*s) ∧ x / (s*s) < _
  constructor
  · apply Rat.not_lt.mp
    intro wrong
    have bad := (Rat.div_lt_iff sp).mp wrong
    have eq : (1/4 : Rat) * (s*s) = binaryScale (2*e-2) := by rw [quarter]; grind
    rw [eq] at bad
    exact Rat.not_lt.mpr low bad
  · apply (Rat.div_lt_iff sp).mpr
    simpa only [Rat.one_mul, ← prod] using high

/-- **Source:** Russinoff, Chapter 7, §7.3, Definition 7.3.
**Definition:** Compute the scaled rational odd-root approximation at precision `n+1`.
**Rationale:** Use the normalized radicand's integer ratio in the odd-root circuit, then
interpret its returned numerator in the original units.
**Formalization:** Encode positive precision as a successor. The low result bit has signed
weight `2^(rootShift x − n − 1)`. -/
def rootApprox (x : Rat) (n : Nat) : Rat :=
  let y := rootNormalized x
  (oddRoot y.num.toNat y.den n : Rat) * binaryScale (rootShift x - n - 1)

end FormalArithmetic.Float
