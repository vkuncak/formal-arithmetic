import FormalArithmetic.Div.Refinement
import FormalArithmetic.Div.Markstein
import FormalArithmetic.Div.RoundPrecisionExact

/-!
# Double-precision fused division

The 53-bit divider reuses the 24-bit reciprocal table. Truncating
the denominator for the lookup leaves a seed with relative error
at most $2^{-22}$ against the original denominator. Additional
refinements recover the missing precision. The first correction uses
the seed twice, the next estimate uses the seed and first correction,
and the final reciprocal refinement uses the first and second
estimates.

For denominators outside the last 1,027 grid points below 2, the rounded
reciprocal error follows from the generic refinement bounds. The finite
certificate covers those 1,027 points. The quotient has one initial
multiplication and one residual update before the final rounding.

## Read the 53-bit schedule from the shared seed

A 53-bit format can carry more denominator bits than the 24-bit
table accepts. The lookup uses the denominator truncated toward
zero to 24 bits. After the lookup, every residual uses the original
53-bit value. `refineReciprocal53` forms $y_1$ from the seed and
first residual, $y_2$ from the first residual and $y_1$, and $y_3$
from the new residual $1-by_1$ and $y_2$. The first quotient update
uses $y_1$. The final operation needs the more accurate $y_3$.

`divdp_reciprocal_bounds` tracks the reciprocal path through the
proof. It includes the exceptional significands $2-k2^{-52}$ for
$k$ from 1 through 1027, via `refineReciprocal53_nearTwo`.
`divdp_firstQuotient_error` checks the quotient path and feeds
the last correction theorem. For Russinoff §11.4, `divdp` is
Definition 11.3 and `divdp_correct` is Theorem 11.2.
-/

namespace FormalArithmetic.Div

open FormalArithmetic.Float

private abbrev round53 (x : Rat) : Rat := (roundPrecision .nearestEven 53 x).value

private abbrev rho : Rat := binaryScale (-53)
private abbrev eps0 : Rat := 1/2^22
private abbrev eps1Raw : Rat := eps0*(eps0+rho*(1+eps0))
private abbrev eps1 : Rat := eps1Raw+rho*(1+eps1Raw)
private abbrev eps2Raw : Rat := eps0*(eps1+rho*(1+eps1))
private abbrev eps2 : Rat := eps2Raw+rho*(1+eps2Raw)
private abbrev eps3Raw : Rat := eps1*(eps2+rho*(1+eps2))
private abbrev delta : Rat := eps0+rho*(1+eps0)

private theorem negMulAdd (b x a : Rat) : (-b)*x+a = a-b*x := by grind

/-- **Source:** Russinoff, Chapter 11, §11.4, reciprocal refinement in Theorem 11.2.
**Statement:** The double schedule's first reciprocal estimate obeys the
relative bound obtained by a single correction. Its last estimate has
relative error strictly below two to the power minus 53.
**Proof:** Follow the three refinement steps and check the constants.
The generic rounding bound covers every denominator except the interval
handled by the exact finite certificate.
**Formalization:** The theorem uses the actual table seed and reciprocal
returns consumed by the quotient schedule. -/
theorem divdp_reciprocal_bounds (b : Rat) (hb0 : 1 ≤ b) (hb1 : b < 2)
    (hExact : precisionExact b 53) :
    let y0 := rcp24 (roundPrecision .towardZero 24 b).value
    let yn := refineReciprocal53 b y0
    let t : Rat := 1/2^22
    let u := binaryScale (-53)
    let e := t*(t+u*(1+t))
    (1-b*yn.1).abs ≤ e + u*(1+e) ∧
      (1-b*yn.2).abs < binaryScale (-53) := by
  let y0 := rcp24 (roundPrecision .towardZero 24 b).value
  let e0 := round53 (1-b*y0)
  let y1 := round53 (y0+e0*y0)
  let e1 := round53 (1-b*y1)
  let y2 := round53 (y0+e0*y1)
  let y3Raw := y1+e1*y2
  let y3 := round53 y3Raw
  have hPair : refineReciprocal53 b y0 = (y1,y3) := by
    unfold refineReciprocal53 fusedMulAdd
    simp only [negMulAdd, y1, e0, e1, y2, y3Raw, y3]
    grind
  have h0 : (1-b*y0).abs ≤ eps0 := truncatedReciprocal_error b hb0 hb1
  have h1 : (1-b*y1).abs ≤ eps1 := (reciprocalRefinement_bounds 53 b y0 y0 eps0 eps0 h0 h0).2
  have h2 : (1-b*y2).abs ≤ eps2 := (reciprocalRefinement_bounds 53 b y0 y1 eps0 eps1 h0 h1).2
  have h3 : (1-b*y3Raw).abs ≤ eps3Raw :=
    (reciprocalRefinement_bounds 53 b y1 y2 eps1 eps2 h1 h2).1
  change (1-b*(refineReciprocal53 b y0).1).abs ≤ eps1 ∧
    (1-b*(refineReciprocal53 b y0).2).abs < binaryScale (-53)
  refine ⟨by rwa [hPair], ?_⟩
  rcases normalized_denominator_cases 53 1027 b (by decide) hb0 hb1 hExact with h | ⟨k,hk,h⟩
  · rw [hPair]
    apply reciprocalRound_awayNearTwo 53 b y3Raw eps3Raw 1027 (by decide)
      hb0 hb1 hExact h3 (by decide +kernel) (by decide +kernel)
    exact Or.inr h
  · rw [show binaryScale (1 - ((53 : Nat) : Int)) = (2^52 : Rat)⁻¹ by decide +kernel, ← Rat.div_def] at h
    dsimp only [y0]
    rw [h, show binaryScale (-53) = (1/2^53 : Rat) by decide +kernel]
    exact refineReciprocal53_nearTwo k hk

/-- **Source:** Russinoff, Chapter 11, §11.4, quotient refinement in Theorem 11.2.
**Statement:** The quotient after its first residual correction is within
one limiting binade spacing of the exact quotient.
**Proof:** The initial relative error follows from the table seed. The
relative error bound for the first reciprocal and the checked constants
give the quotient refinement hypothesis.
**Formalization:** The same seed and fused residual occur in the executable
double-precision schedule. -/
theorem divdp_firstQuotient_error (a b : Rat) (ha0 : 1 ≤ a) (ha1 : a < 2)
    (hb0 : 1 ≤ b) (hb1 : b < 2) (hExact : precisionExact b 53) :
    let y0 := rcp24 (roundPrecision .towardZero 24 b).value
    let q0 := (roundPrecision .nearestEven 53 (a*y0)).value
    let y1 := (refineReciprocal53 b y0).1
    let r0 := fusedMulAdd .nearestEven 53 (-b) q0 a
    let q1 := fusedMulAdd .nearestEven 53 r0 y1 q0
    let e : Int := if b < a then 0 else -1
    (q1-a/b).abs < binaryScale (e+1-53) := by
  let y0 := rcp24 (roundPrecision .towardZero 24 b).value
  let q0 := round53 (a*y0)
  let y1 := (refineReciprocal53 b y0).1
  have h0 : (1-b*y0).abs ≤ eps0 := truncatedReciprocal_error b hb0 hb1
  have h1 : (1-b*y1).abs ≤ eps1 := (divdp_reciprocal_bounds b hb0 hb1 hExact).1
  have hq0 : (1-(b/a)*q0).abs ≤ delta := initialQuotient_error 53 a b y0 eps0 (by grind) h0
  have hq := quotientRefinement_absolute 53 a b q0 y1 delta eps1 (by decide)
    ha0 ha1 hb0 hb1 hq0 h1 (by decide +kernel)
  let r0 := round53 (a-b*q0)
  change (round53 (q0+r0*y1)-a/b).abs < _ at hq
  change (fusedMulAdd .nearestEven 53 (fusedMulAdd .nearestEven 53 (-b) q0 a) y1 q0-a/b).abs < _
  simp only [fusedMulAdd, negMulAdd]
  change (round53 (r0*y1+q0)-a/b).abs < _
  rwa [Rat.add_comm]


/-- **Source:** Russinoff, Chapter 11, §11.4, Theorem 11.2.
**Statement:** The double-precision fused division schedule returns the
correctly rounded quotient of any normalized 53-exact operands.
**Proof:** The first corrected quotient is faithful and the final reciprocal
is accurate enough for the one-step correction theorem. Both conditions
refer to the actual values used by the executable schedule.
**Formalization:** The theorem quantifies over the supplied rounding mode
and uses exact rational division followed by one precision rounding
as its specification. -/
theorem divdp_correct (a b : Rat) (mode : RoundingMode)
    (ha0 : 1 ≤ a) (ha1 : a < 2) (hb0 : 1 ≤ b) (hb1 : b < 2)
    (ha : precisionExact a 53) (hb : precisionExact b 53) :
    divdp a b mode = (roundPrecision mode 53 (a/b)).value := by
  let y0 := rcp24 (roundPrecision .towardZero 24 b).value
  let q0 := round53 (a*y0)
  let ys := refineReciprocal53 b y0
  let r0 := fusedMulAdd .nearestEven 53 (-b) q0 a
  let q1 := fusedMulAdd .nearestEven 53 r0 ys.1 q0
  have hq : precisionExact q1 53 :=
    roundPrecision_output_exact .nearestEven 53 (by decide) (r0*ys.1+q0)
  have hh := divdp_firstQuotient_error a b ha0 ha1 hb0 hb1 hb
  dsimp only at hh
  change (q1-a/b).abs < _ at hh
  rw [Rat.abs_sub_comm] at hh
  have hr : (1-b*ys.2).abs < binaryScale (-53) :=
    (divdp_reciprocal_bounds b hb0 hb1 hb).2
  exact finalCorrection 53 (by decide) a b ys.2 q1 mode
    ha0 ha1 hb0 hb1 ha hb hq hh hr

end FormalArithmetic.Div
