import FormalArithmetic.Div.Markstein
import FormalArithmetic.Div.Refinement
import FormalArithmetic.Div.RoundPrecisionExact

/-!
# The single-precision division schedule

The 24-bit divider needs two approximations at the last step.
Its preliminary quotient must be close enough for exact subtraction,
and its reciprocal must be accurate enough to round the correction.
The table starts with relative reciprocal error below $2^{-23}$. One
reciprocal refinement supplies the multiplier for two quotient
corrections. For most denominators the rounded reciprocal error is
strictly below $2^{-24}$ by a common bound. Seven significands just
below two require individual checks. The two paths then meet
Markstein’s conditions on all normalized 24-bit inputs.

## Read the 24-bit schedule from its two paths

The reciprocal path starts with `rcp24` and uses
`refineReciprocal24` to correct the table result once. The quotient
path starts by multiplying $a$ by the table result. It then uses
the refined reciprocal once to obtain a faithful quotient and again
to round the final correction. On normalized, exact 24-bit inputs,
the first path supplies the error bound on $y$ and the second
supplies the distance bound on $q$ expected by `finalCorrection`.

The seven exceptional denominators are $2-k2^{-23}$ for $k$ from
1 through 7. `refineReciprocal24_nearTwo` covers them individually.
Together with the analytic error bound for the other inputs, this
makes the proof cover the entire denominator range. The interface for
Russinoff §11.4 is `divsp` (Definition 11.2), checked by
`divsp_correct` (Theorem 11.1).
-/

namespace FormalArithmetic.Div
open FormalArithmetic.Float

/-- **Source:** Russinoff, §11.4, Definition 11.2 and Theorem 11.1.
**Statement:** The actual 24-bit FMA division schedule returns the selected precision
rounding of the exact quotient on normalized precision-exact inputs.
**Proof:** Combine the verified reciprocal seed, reciprocal refinement, seven exceptional
denominator cases, and quotient refinement. Apply the exact final FMA correction.
**Formalization:** The conclusion uses the project's rounding modes with unrestricted exponent. -/
theorem divsp_correct (a b : Rat) (mode : RoundingMode)
    (a0 : 1 ≤ a) (a1 : a < 2) (b0 : 1 ≤ b) (b1 : b < 2)
    (ea : precisionExact a 24) (eb : precisionExact b 24) :
    divsp a b mode = (roundPrecision mode 24 (a/b)).value := by
  let y0 := rcp24 b
  let e0 := (roundPrecision .nearestEven 24 (1-b*y0)).value
  let yraw := y0 + e0*y0
  let y1 := (roundPrecision .nearestEven 24 yraw).value
  let q0 := (roundPrecision .nearestEven 24 (a*y0)).value
  let r0 := (roundPrecision .nearestEven 24 (a-b*q0)).value
  let q1 := (roundPrecision .nearestEven 24 (q0+r0*y1)).value
  let rho := binaryScale (-24)
  let eps0 : Rat := 1/2^23
  let epsRaw := eps0*(eps0+rho*(1+eps0))
  let eps1 := epsRaw + rho*(1+epsRaw)
  let delta := eps0 + rho*(1+eps0)
  have h0 : (1-b*y0).abs ≤ eps0 := Rat.le_of_lt (rcp24_correct b b0 b1 eb).2.2
  have recBounds := reciprocalRefinement_bounds 24 b y0 y0 eps0 eps0 h0 h0
  change (1-b*yraw).abs ≤ epsRaw ∧ (1-b*y1).abs ≤ eps1 at recBounds
  have yval : refineReciprocal24 b y0 = y1 := by
    dsimp [refineReciprocal24,fusedMulAdd,y1,yraw,e0]
    rw [show -b*y0+1 = 1-b*y0 by grind, Rat.add_comm]
  have accurate : (1-b*y1).abs < binaryScale (-24) := by
    rcases normalized_denominator_cases 24 7 b (by decide) b0 b1 eb with away | ⟨k,hk,near⟩
    · exact reciprocalRound_awayNearTwo 24 b yraw epsRaw 7 (by decide) b0 b1 eb recBounds.1
        (by decide +kernel) (by decide +kernel) (Or.inr away)
    · have d : b = 2-((k+1 : Nat) : Rat)/(2 : Rat)^23 := by
        rw [near, Rat.div_def, show binaryScale (1-(24 : Nat)) = ((2 : Rat)^23)⁻¹ by decide +kernel]
      have h := refineReciprocal24_nearTwo k hk
      dsimp only at h
      rw [← d] at h
      rw [← yval]
      rw [show binaryScale (-24) = (1 : Rat)/2^24 by decide +kernel]
      exact h
  have hq0 : (1-(b/a)*q0).abs ≤ delta :=
    initialQuotient_error 24 a b y0 eps0 (by grind) h0
  have faithful := quotientRefinement_absolute 24 a b q0 y1 delta eps1 (by decide) a0 a1 b0 b1
    hq0 recBounds.2 (by decide +kernel)
  change (q1-a/b).abs < _ at faithful
  have faithful' : (a/b-q1).abs < binaryScale ((if b<a then 0 else -1 : Int)+1-24) := by
    rwa [show a/b-q1 = -(q1-a/b) by grind, Rat.abs_neg]
  have qExact : precisionExact q1 24 := roundPrecision_output_exact .nearestEven 24 (by decide) _
  have final := finalCorrection 24 (by decide) a b y1 q1 mode a0 a1 b0 b1 ea eb qExact faithful' accurate
  have r0eq : fusedMulAdd .nearestEven 24 (-b) q0 a = r0 := by
    unfold fusedMulAdd; rw [show -b*q0+a = a-b*q0 by grind]
  have q1eq : fusedMulAdd .nearestEven 24 r0 y1 q0 = q1 := by
    unfold fusedMulAdd; rw [Rat.add_comm]
  change fusedMulAdd mode 24 (fusedMulAdd .nearestEven 24 (-b)
    (fusedMulAdd .nearestEven 24 (fusedMulAdd .nearestEven 24 (-b) q0 a) (refineReciprocal24 b y0) q0) a)
    (refineReciprocal24 b y0)
    (fusedMulAdd .nearestEven 24 (fusedMulAdd .nearestEven 24 (-b) q0 a) (refineReciprocal24 b y0) q0) = _
  rwa [r0eq,yval,q1eq]

end FormalArithmetic.Div
