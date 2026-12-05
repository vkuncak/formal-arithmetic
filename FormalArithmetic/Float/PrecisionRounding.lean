import FormalArithmetic.Float.Normalization
import FormalArithmetic.Float.Rounding

/-!
# Significand precision and denormals

Choosing a rounding mode settles which neighbor wins. Finding the
neighbors themselves depends on how far apart representable values are
at the input's magnitude. A positive significand precision $p$ retains
$p$ bits starting at the leading one. For a value with binary exponent
$e$, the last retained bit has weight $2^{e+1-p}$. Use that weight as
the step of the grid from the preceding section. The grid includes the first point of the next binade
(the next interval between consecutive powers of two), so a carry out
of the significand is accounted for by the exact rational output.

For denormals the least significant bit always has weight $2^{E+1-p}$,
where $2^E$ is the smallest positive normal. Substituting the book's
effective precision $p+e-E$ into the ordinary formula cancels $e$.
The fixed grid therefore also works when the effective precision is
zero or negative. At precision $4$ and $E=-2$, the denormal grid step
is $1/32$. The input $15/64$ is halfway from the largest denormal
$7/32$ to the smallest normal $1/4$, and rounds to $1/4$ under
nearest-even.

At the normal/denormal boundary, two tests for tininess can differ.
One compares the exact input magnitude to the smallest normal. The
other first rounds at precision $p$ with an unrestricted exponent, then
compares that rounded magnitude. The latter uses the precision-rounded
value even when the value returned from the denormal grid is different.

## Choosing the step before applying the mode

Take $31/16=1.1111_2$ at precision four. The retained step is $1/8$
in this interval. Nearest-even chooses $2$ at the midpoint between
$15/8$ and $2$, whose indices on the input grid are 15 and 16.
A floating-point datapath then carries into the next exponent.
At the other end of the range, with $E=-2$, the denormal step
is $1/32$ for inputs down to zero. The input $1/128$ rounds to zero
under nearest-even and to $1/32$ toward positive infinity.

Follow three values for the input $15/64$ above. The exact input
is below $1/4$. At precision four with unrestricted exponent, the
step is $1/64$ and the input is already on it. The denormal output
rounds to $1/4$ on its coarser $1/32$ grid. The after-rounding
tininess rule of §6.7 looks at the unrestricted-precision result.
To signal underflow also requires inexactness on the denormal grid.
For example, $7/32$ is tiny under both timing rules and leaves the
underflow flag clear.

The grid choice is executable in `roundPrecision` and `roundDenormal`.
The latter agrees with the effective precision of Definition 6.9 by
`roundDenormal_eq_precision`. Read `isTiny` for the magnitude
comparison and `underflows_iff` for the condition that also requires
a change of value.
-/

namespace FormalArithmetic.Float

/-- **Source:** Russinoff, Chapter 6, Definitions 6.2–6.7.
**Definition:** Round a rational input to the specified number of significant bits.
**Rationale:** The last retained bit determines the grid spacing in the input binade.
**Formalization:** Precision is signed so the same formula covers the effective
precisions in the denormal definition. The book gives odd rounding for precision
greater than one. -/
def roundPrecision (mode : RoundingMode) (precision : Int) (input : Rat) : Rounded :=
  roundGrid mode (binaryScale (binaryExponent input + 1 - precision)) input

/-- **Source:** Russinoff, Chapter 6, §§6.1–6.5.
**Statement:** A rational that is already a multiple of its precision grid rounds
to itself with the inexact flag clear.
**Proof:** Apply exact grid rounding at the positive step computed from the exponent.
**Formalization:** The caller supplies an integer coefficient as witness. -/
theorem roundPrecision_onGrid (mode : RoundingMode) (precision : Int) (input : Rat) (index : Int)
    (exact : input = (index : Rat) * binaryScale (binaryExponent input + 1 - precision)) :
    roundPrecision mode precision input = ⟨input, false⟩ := by
  let step := binaryScale (binaryExponent input + 1 - precision)
  change roundGrid mode step input = ⟨input, false⟩
  rw [exact]
  exact roundGrid_onGrid _ _ (Rat.ne_of_gt (binaryScale_pos _)) _

/-- **Source:** Russinoff, Chapter 6, Lemmas 6.7, 6.22, 6.38 and 6.53.
**Statement:** A number exact at the target binary precision is returned unchanged
with the inexact flag clear.
**Proof:** Precision exactness supplies the grid coefficient.
**Formalization:** Use the Chapter 4 exactness predicate with a natural precision. -/
theorem roundPrecision_exact (mode : RoundingMode) (precision : Nat) (input : Rat)
    (representable : precisionExact input precision) :
    roundPrecision mode precision input = ⟨input, false⟩ := by
  obtain ⟨index, hi⟩ := (precisionExact_iff_grid input precision).mp representable
  exact roundPrecision_onGrid mode precision input index hi

/-- **Source:** Russinoff, Chapter 6, Definition 6.9.
**Definition:** Round on the fixed denormal grid of a format with the given precision
and exponent of its smallest positive normal.
**Rationale:** All finite denormals are integral multiples of the same step.
**Formalization:** The output may be zero or reach the smallest normal. -/
def roundDenormal (mode : RoundingMode) (precision minNormalExponent : Int) (input : Rat) : Rounded :=
  roundGrid mode (binaryScale (minNormalExponent + 1 - precision)) input

/-- **Source:** Russinoff, Chapter 6, Definition 6.9.
**Statement:** Rounding on the fixed grid agrees with rounding at the book's
effective precision.
**Proof:** Substituting that precision cancels the input exponent.
**Formalization:** Both the value and inexact flag agree, including for negative
effective precision. -/
theorem roundDenormal_eq_precision (mode : RoundingMode) (precision minNormalExponent : Int)
    (input : Rat) :
    roundDenormal mode precision minNormalExponent input =
      roundPrecision mode (precision + binaryExponent input - minNormalExponent) input := by
  unfold roundDenormal roundPrecision
  rw [show binaryExponent input + 1 - (precision + binaryExponent input - minNormalExponent) =
    minNormalExponent + 1 - precision by omega]

/-- **Source:** Russinoff, Chapter 6, §6.7.
**Definition:** Choose whether to test tininess before or after precision rounding.
**Rationale:** Fine precision rounding can carry into the smallest normal.
**Formalization:** A two-way selection used on finite rationals. -/
inductive TininessMode where
  | beforeRounding
  | afterRounding
  deriving DecidableEq, Repr

/-- **Source:** Russinoff, Chapter 6, §6.7.
**Definition:** Test whether the magnitude used for the chosen tininess criterion is
below the smallest normal.
**Rationale:** After-rounding tininess uses the ordinary precision rounded result
with unrestricted exponent.
**Formalization:** Tininess and inexactness may be tested independently. -/
def isTiny (timing : TininessMode) (mode : RoundingMode) (precision minNormalExponent : Int)
    (input : Rat) : Bool :=
  let tested :=
    match timing with
    | .beforeRounding => input
    | .afterRounding => (roundPrecision mode precision input).value
  decide (tested.abs < binaryScale minNormalExponent)

/-- **Source:** Russinoff, Chapter 6, §6.7.
**Definition:** Detect underflow for an inexact denormal-rounded result according
to the selected tininess rule.
**Rationale:** For gradual underflow, a tiny result only raises the flag if rounding
loses information.
**Formalization:** Inputs are the finite arithmetic results in the denormal range.
The bit-level threshold shortcuts in Lemmas 6.108 and 6.110 are separate. -/
def underflows (timing : TininessMode) (mode : RoundingMode) (precision minNormalExponent : Int)
    (input : Rat) : Bool :=
  isTiny timing mode precision minNormalExponent input &&
    (roundDenormal mode precision minNormalExponent input).inexact

/-- **Source:** Russinoff, Chapter 6, §6.7.
**Statement:** An exact multiple of the denormal grid step does not signal underflow.
**Proof:** Exact grid rounding clears the inexact bit.
**Formalization:** This holds for both choices of when to test tininess. -/
theorem underflows_onGrid (timing : TininessMode) (mode : RoundingMode) (precision minNormalExponent : Int)
    (index : Int) :
    underflows timing mode precision minNormalExponent
      ((index : Rat) * binaryScale (minNormalExponent + 1 - precision)) = false := by
  unfold underflows roundDenormal
  rw [roundGrid_onGrid _ _ (Rat.ne_of_gt (binaryScale_pos _))]
  simp

/-- **Source:** Russinoff, Chapter 6, §6.7.
**Statement:** Underflow signals exactly when the selected tininess test succeeds
and the denormal-rounded value differs from the input.
**Proof:** The inexact flag is equivalent to a change of value on the fixed grid.
**Formalization:** The two rounding conventions share the same exactness criterion. -/
theorem underflows_iff (timing : TininessMode) (mode : RoundingMode) (precision minNormalExponent : Int)
    (input : Rat) :
    underflows timing mode precision minNormalExponent input = true ↔
      isTiny timing mode precision minNormalExponent input = true ∧
      (roundDenormal mode precision minNormalExponent input).value ≠ input := by
  unfold underflows roundDenormal
  rw [roundGrid_inexact_eq_valueChange _ _ _ (Rat.ne_of_gt (binaryScale_pos _))]
  simp

end FormalArithmetic.Float
