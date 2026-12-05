import FormalArithmetic.Div.ReciprocalCorrect

/-!
# Quantifying the refinement steps

With exact arithmetic a Newton reciprocal correction squares the
residual $1-by$. An error bound for the machine calculation must
also pay for each rounding along the way. At precision $p$, rounding
to nearest-even moves a value by at most half its local grid spacing.
The magnitude of a nonzero input is at least the first point in its
binade, giving a relative bound of $2^{-p}$.

The residual of a reciprocal estimate is $1-by$. To refine the estimate,
round that residual and add its product with a current reciprocal
estimate. With exact arithmetic, using the same estimate twice would
square the residual. The bounds below account for rounding the residual
and the final update separately.

## Two different residuals

The quotient residual asks how far $bq$ is from the original
dividend. In exact arithmetic, an update $q'=q+(a-bq)y$ changes the
quotient error according to
$$a/b-q'=(a/b-q)(1-by).$$
A better reciprocal therefore shrinks the quotient error, provided
the rounding of the two fused operations stays small. For instance,
if the reciprocal product error is at most $1/16$, the exact-arithmetic
update keeps at most $1/16$ of the old error. The actual bound also
charges for one rounding of the residual and one rounding of the sum.

The reciprocal residual instead asks how far $by$ is from 1.
An update from $y_1$ using $y_2$ changes $1-by_1$ to
$(1-by_1)(1-by_2)$ in exact arithmetic. Setting $y_2=y_1$ gives the
squaring rule used by the first refinement. The double-precision
schedule also uses mixed estimates, so the proof keeps both error
bounds available separately.

Use `initialQuotient_error` for the rounded product in §11.2,
Lemma 11.2. `quotientRefinement_error` and
`quotientRefinement_absolute` give the next quotient update in
Lemma 11.4. The reciprocal counterpart in §11.3, Lemma 11.5 is
`reciprocalRefinement_bounds`. `reciprocalRound_awayNearTwo`
and `normalized_denominator_cases` implement the split used for
Lemma 11.6. `truncatedReciprocal_error` is the interface to the
truncated lookup for Lemma 11.8.
-/

namespace FormalArithmetic.Div

open FormalArithmetic.Float

private theorem abs_le_bounds {x bound : Rat} : x.abs ≤ bound ↔ -bound ≤ x ∧ x ≤ bound := by
  by_cases hx : 0 ≤ x
  · rw [Rat.abs_of_nonneg hx]
    constructor <;> intro h <;> grind
  · have hn := Rat.le_of_lt (Rat.not_le.mp hx)
    rw [Rat.abs_of_nonpos hn]
    constructor <;> intro h <;> grind

private theorem nearestGrid_bound (step x : Rat) (hs : 0 < step) :
    ((roundGrid .nearestEven step x).value - x).abs ≤ (1/2 : Rat)*step := by
  apply abs_le_bounds.mpr
  rw [← Rat.neg_mul]
  by_cases hx : x < 0
  · have hn : 0 ≤ -x := by grind
    have hneg : (roundGrid .nearestEven step x).value =
        -(roundGrid .nearestEven step (-x)).value := by
      simp [roundGrid, hx, Rat.not_lt.mpr hn, roundIncrement]
    rw [hneg]
    obtain ⟨hl, hu⟩ := nearestGrid_error_nonneg step (-x) hs hn
    have hm : -(1/2 : Rat) * step = -((1/2 : Rat) * step) := Rat.neg_mul _ _
    rw [hm] at hl
    constructor <;> grind
  · exact nearestGrid_error_nonneg step x hs (Rat.not_lt.mp hx)

/-- **Source:** Russinoff, Chapter 6, nearest-even half-ULP estimate, and Chapter 11, Lemma 11.2.
**Statement:** A nearest-even result at precision `p` differs from the input
by at most two to the power minus `p` times the input's magnitude.
**Proof:** The local absolute error is at most half a grid step. Compare
the local binade's lower endpoint with the input's magnitude.
**Formalization:** The absolute value handles either sign, and zero is
fixed by rounding. -/
theorem nearestPrecision_error (p : Int) (x : Rat) :
    ((roundPrecision .nearestEven p x).value - x).abs ≤ binaryScale (-p) * x.abs := by
  by_cases hx : x = 0
  · subst x
    unfold roundPrecision
    let step := binaryScale (binaryExponent 0 + 1 - p)
    have hs := Rat.ne_of_gt (binaryScale_pos (binaryExponent 0 + 1 - p))
    have hz := roundGrid_onGrid .nearestEven step hs 0
    simp only [Rat.intCast_zero, Rat.zero_mul] at hz
    change ((roundGrid .nearestEven step 0).value - 0).abs ≤ binaryScale (-p) * (0 : Rat).abs
    rw [hz]
    simp [Rat.sub_self]
  · let e := binaryExponent x
    let step := binaryScale (e + 1 - p)
    have h := nearestGrid_bound step x (binaryScale_pos _)
    have hl := (binaryExponent_bounds x hx).1
    have hscale : (1/2 : Rat) * step = binaryScale e * binaryScale (-p) := by
      rw [← show binaryScale (-1) = (1/2 : Rat) by decide +kernel]
      dsimp only [step]
      rw [← binaryScale_add, ← binaryScale_add]
      congr 1
      omega
    unfold roundPrecision
    change ((roundGrid .nearestEven step x).value - x).abs ≤ binaryScale (-p) * x.abs
    rw [hscale] at h
    rw [Rat.mul_comm]
    exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right hl (Rat.le_of_lt (binaryScale_pos _)))

private theorem abs_mul (x y : Rat) : (x*y).abs = x.abs*y.abs := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg hy, Rat.abs_of_nonneg (Rat.mul_nonneg hx hy)]
  · have hy' := Rat.le_of_lt (Rat.not_le.mp hy)
    have hm : x*y ≤ 0 := by simpa using Rat.mul_le_mul_of_nonneg_left hy' hx
    rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonpos hy', Rat.abs_of_nonpos hm, Rat.mul_neg]
  · have hx' := Rat.le_of_lt (Rat.not_le.mp hx)
    have hm : x*y ≤ 0 := by simpa using Rat.mul_le_mul_of_nonneg_right hx' hy
    rw [Rat.abs_of_nonpos hx', Rat.abs_of_nonneg hy, Rat.abs_of_nonpos hm, Rat.neg_mul]
  · have hx' := Rat.le_of_lt (Rat.not_le.mp hx)
    have hy' := Rat.le_of_lt (Rat.not_le.mp hy)
    have hm : 0 ≤ x*y := by
      have := Rat.mul_nonneg (a := -x) (b := -y) (by grind) (by grind)
      simpa only [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using this
    rw [Rat.abs_of_nonpos hx', Rat.abs_of_nonpos hy', Rat.abs_of_nonneg hm,
      Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

private theorem abs_add_le (x y : Rat) : (x+y).abs ≤ x.abs + y.abs := by
  have hx := abs_le_bounds.mp (Rat.le_refl (a := x.abs))
  have hy := abs_le_bounds.mp (Rat.le_refl (a := y.abs))
  exact abs_le_bounds.mpr ⟨by grind, by grind⟩

private theorem abs_one_sub_le_add {x eps : Rat} (h : (1-x).abs ≤ eps) :
    x.abs ≤ 1+eps := by
  have h0 := abs_le_bounds.mp h
  exact abs_le_bounds.mpr ⟨by grind, by grind⟩

private theorem abs_mul_mono {x y a b : Rat}
    (hx : x.abs ≤ a) (hy : y.abs ≤ b) : (x*y).abs ≤ a*b := by
  rw [abs_mul]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hx Rat.abs_nonneg)
  exact Rat.mul_le_mul_of_nonneg_left hy (Rat.le_trans Rat.abs_nonneg hx)

private theorem roundedResidual {b x ε : Rat} (p : Int) (h : (1 - b*x).abs ≤ ε) :
    let y := (roundPrecision .nearestEven p x).value
    (1 - b*y).abs ≤ ε + binaryScale (-p) * (1+ε) := by
  dsimp only
  let y := (roundPrecision .nearestEven p x).value
  let rho := binaryScale (-p)
  have hs := nearestPrecision_error p x
  have hm := Rat.mul_le_mul_of_nonneg_left hs (Rat.abs_nonneg (x := b))
  have hw : (b*(y-x)).abs ≤ rho * (1+ε) := by
    rw [abs_mul]
    apply Rat.le_trans hm
    rw [show b.abs * (rho*x.abs) = rho * (b*x).abs by rw [abs_mul]; grind]
    exact Rat.mul_le_mul_of_nonneg_left (abs_one_sub_le_add h) (Rat.le_of_lt (binaryScale_pos _))
  have he : 1-b*y = (1-b*x) + -(b*(y-x)) := by grind
  change (1-b*y).abs ≤ ε + rho * (1+ε)
  rw [he]
  apply Rat.le_trans (abs_add_le _ _)
  rw [Rat.abs_neg]
  grind

/-- **Source:** Russinoff, Chapter 11, §11.3, Lemma 11.5.
**Statement:** Bound the residual after one reciprocal update both before and
after the last rounding.
**Proof:** The update cancels the old residual. What remains is the product
of the original residuals and the rounding error in the first residual,
scaled by the second reciprocal. Apply the relative rounding bound again
to obtain the rounded result.
**Formalization:** Both inputs may be the same estimate. The statement also
covers the schedule that uses two different estimates. -/
theorem reciprocalRefinement_bounds (p : Int) (b y1 y2 eps1 eps2 : Rat)
    (h1 : (1-b*y1).abs ≤ eps1) (h2 : (1-b*y2).abs ≤ eps2) :
    let rho := binaryScale (-p)
    let e := (roundPrecision .nearestEven p (1-b*y1)).value
    let y := y1 + e*y2
    let eps := eps1 * (eps2 + rho*(1+eps2))
    (1-b*y).abs ≤ eps ∧
      (1-b*(roundPrecision .nearestEven p y).value).abs ≤ eps + rho*(1+eps) := by
  let rho := binaryScale (-p)
  let u1 := 1-b*y1
  let u2 := 1-b*y2
  let e := (roundPrecision .nearestEven p u1).value
  let y := y1 + e*y2
  let eps := eps1 * (eps2 + rho*(1+eps2))
  have hr := nearestPrecision_error p u1
  have he : 1-b*y = u1*u2 + (e-u1)*(-(b*y2)) := by
    dsimp only [y, u1, u2]
    grind
  have he' : (e-u1).abs ≤ rho*eps1 :=
    Rat.le_trans hr (Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (binaryScale_pos _)))
  have hy' : (-(b*y2)).abs ≤ 1+eps2 := by
    rw [Rat.abs_neg]
    exact abs_one_sub_le_add h2
  have h3 : (1-b*y).abs ≤ eps := by
    rw [he]
    apply Rat.le_trans (abs_add_le _ _)
    have hA : (u1*u2).abs ≤ eps1*eps2 := abs_mul_mono h1 h2
    have hB := abs_mul_mono he' hy'
    dsimp only [eps]
    have hh : eps1 * (eps2 + rho * (1 + eps2)) = eps1*eps2 + (rho*eps1)*(1+eps2) := by grind
    rw [hh]
    grind
  exact ⟨h3, roundedResidual p h3⟩


/-- **Source:** Russinoff, Chapter 11, §11.2, Lemma 11.2.
**Statement:** Multiplying by a reciprocal approximation and rounding adds
at most one relative rounding error to the initial residual bound.
**Proof:** Before rounding, the scaled quotient residual equals the
reciprocal residual. Apply the nearest-even residual estimate.
**Formalization:** The relative quotient error is represented as
`|1 - (b/a)*q|` over exact rationals. -/
theorem initialQuotient_error (p : Int) (a b y eps : Rat) (ha : 0 < a)
    (h : (1-b*y).abs ≤ eps) :
    (1 - (b/a)*(roundPrecision .nearestEven p (a*y)).value).abs ≤
      eps + binaryScale (-p)*(1+eps) := by
  have he : (b/a)*(a*y) = b*y := by
    rw [← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt ha)]
  have h' : (1-(b/a)*(a*y)).abs ≤ eps := by rwa [he]
  exact roundedResidual p h'

private theorem quotientRefinedRaw (p : Int) (a b q y delta eps : Rat)
    (ha : 0 < a) (hb : 0 < b) (hq : (1-(b/a)*q).abs ≤ delta)
    (hy : (1-b*y).abs ≤ eps) :
    let rho := binaryScale (-p)
    let r := (roundPrecision .nearestEven p (a-b*q)).value
    let q' := q+r*y
    (1-(b/a)*q').abs ≤ delta*eps + rho*delta*(1+eps) := by
  let rho := binaryScale (-p)
  let c := b/a
  let v := 1-c*q
  let u := 1-b*y
  let rExact := a-b*q
  let r := (roundPrecision .nearestEven p rExact).value
  let q' := q+r*y
  have hac : a*c = b := by
    dsimp only [c]
    rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt ha)]
  have hr : rExact = a*v := by
    dsimp only [rExact, v]
    grind
  have he : 1-c*q' = v*u + ((rExact-r)*c)*y := by
    dsimp only [q', v, u, rExact]
    grind
  have hrn := nearestPrecision_error p rExact
  have hp : 0 < rho := binaryScale_pos _
  have hE : (rExact-r).abs ≤ rho*(a*delta) := by
    rw [Rat.abs_sub_comm]
    apply Rat.le_trans hrn
    apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt hp)
    rw [hr, abs_mul, Rat.abs_of_nonneg (Rat.le_of_lt ha)]
    exact Rat.mul_le_mul_of_nonneg_left hq (Rat.le_of_lt ha)
  have hc : 0 ≤ c := by
    unfold c
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.le_of_lt hb) (Rat.le_of_lt (Rat.inv_pos.mpr ha))
  have hY : (b*y).abs ≤ 1+eps := abs_one_sub_le_add hy
  have hR : (((rExact-r)*c)*y).abs ≤ rho*delta*(1+eps) := by
    rw [Rat.mul_assoc, abs_mul, abs_mul, Rat.abs_of_nonneg hc]
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hE
      (Rat.mul_nonneg hc Rat.abs_nonneg))
    have hh : (rho*(a*delta))*(c*y.abs) = (rho*delta)*(b*y).abs := by
      rw [abs_mul, Rat.abs_of_nonneg (Rat.le_of_lt hb)]
      grind
    rw [hh]
    exact Rat.mul_le_mul_of_nonneg_left hY
      (Rat.mul_nonneg (Rat.le_of_lt hp) (Rat.le_trans Rat.abs_nonneg hq))
  change (1-c*q').abs ≤ delta*eps + rho*delta*(1+eps)
  rw [he]
  apply Rat.le_trans (abs_add_le _ _)
  have hVU : (v*u).abs ≤ delta*eps := abs_mul_mono hq hy
  grind

/-- **Source:** Russinoff, Chapter 11, §11.2, Lemma 11.4, first inequality.
**Statement:** Bound the relative residual after rounding the residual and
using it to correct a quotient.
**Proof:** Multiply the reciprocal and quotient residual bounds, then account
for the residual rounding and the last nearest-even rounding.
**Formalization:** Both steps use the book's unbounded-exponent rounding
with precision `p`. -/
theorem quotientRefinement_error (p : Int) (a b q y delta eps : Rat)
    (ha : 0 < a) (hb : 0 < b) (hq : (1-(b/a)*q).abs ≤ delta)
    (hy : (1-b*y).abs ≤ eps) :
    let rho := binaryScale (-p)
    let r := (roundPrecision .nearestEven p (a-b*q)).value
    let q' := (roundPrecision .nearestEven p (q+r*y)).value
    (1-(b/a)*q').abs ≤ rho + (1+rho)*delta*eps +
      rho*delta*(1+eps) + rho^2*delta*(1+eps) := by
  have h := quotientRefinedRaw p a b q y delta eps ha hb hq hy
  dsimp only at h
  have h' := roundedResidual p h
  dsimp only at h'
  have he :
      delta*eps + binaryScale (-p)*delta*(1+eps) +
        binaryScale (-p)*(1+(delta*eps + binaryScale (-p)*delta*(1+eps))) =
      binaryScale (-p) + (1+binaryScale (-p))*delta*eps +
        binaryScale (-p)*delta*(1+eps) + binaryScale (-p)^2*delta*(1+eps) := by grind
  rwa [he] at h'


private theorem nearestGrid_nearPoint (step x : Rat) (index : Int) (hs : 0 < step) (hx : 0 ≤ x)
    (hl : (index : Rat)*step - (1/2 : Rat)*step < x)
    (hu : x < (index : Rat)*step + (1/2 : Rat)*step) :
    (roundGrid .nearestEven step x).value = (index : Rat)*step := by
  let scaled := x/step
  have hlo : (index : Rat) - 1/2 < scaled := by
    apply (Rat.lt_div_iff hs).mpr
    have h : ((index : Rat) - 1/2)*step = (index : Rat)*step - (1/2 : Rat)*step := by grind
    rw [h]
    exact hl
  have hhi : scaled < (index : Rat) + 1/2 := by
    apply (Rat.div_lt_iff hs).mpr
    rw [Rat.add_mul]
    exact hu
  have hn := Rat.not_lt.mpr hx
  simp only [roundGrid, hn, decide_false, Bool.false_eq_true, ↓reduceIte]
  change
    ((scaled.floor +
      ((roundIncrement .nearestEven false (decide (scaled.floor % 2 = 1))
        (guardSticky (scaled - (scaled.floor : Rat))).1
        (guardSticky (scaled - (scaled.floor : Rat))).2).toNat : Nat) : Int) : Rat) * step =
      (index : Rat) * step
  by_cases h : (index : Rat) ≤ scaled
  · have hlo' : index ≤ scaled.floor := Rat.le_floor_iff.mpr h
    have hhi' : scaled.floor < index+1 := Rat.floor_lt_iff.mpr (by
      simp only [Rat.intCast_add, Rat.intCast_one]
      have hh : (1/2 : Rat) < 1 := by decide +kernel
      grind)
    have he : scaled.floor = index := by omega
    have hf : ¬ (1/2 : Rat) ≤ scaled - (index : Rat) := by
      have ht : scaled - (index : Rat) < (1/2 : Rat) := by grind
      exact Rat.not_le.mpr ht
    simp [he, roundIncrement, guardSticky, hf]
  · have hhi' : scaled.floor < index := Rat.floor_lt_iff.mpr (Rat.not_le.mp h)
    have hlo' : index - 1 ≤ scaled.floor := Rat.le_floor_iff.mpr (by
      simp only [Rat.intCast_sub, Rat.intCast_one]
      have hh : (1/2 : Rat) < 1 := by decide +kernel
      grind)
    have he : scaled.floor = index - 1 := by omega
    have hf : (1/2 : Rat) < scaled - ((index-1 : Int) : Rat) := by
      simp only [Rat.intCast_sub, Rat.intCast_one]
      have hh : (1/2 : Rat) + 1/2 = 1 := by decide +kernel
      grind
    rw [he, roundIncrement_exact]
    have hh : (decide ((1/2 : Rat) < scaled - ((index-1 : Int) : Rat)) ||
        (decide (scaled - ((index-1 : Int) : Rat) = (1/2 : Rat)) &&
          decide ((index-1) % 2 = 1))) = true := by simp only [hf, decide_true, Bool.true_or]
    rw [hh]
    change (((index - 1 + 1 : Int) : Rat)*step) = (index : Rat)*step
    rw [Int.sub_add_cancel]

private theorem power_at_grid (p : Nat) (e : Int) (hp : 0 < p) :
    binaryScale e = ((2^(p-1) : Int) : Rat) * binaryScale (e+1-p) := by
  have he : (p-1 : Nat) + (e+1-p) = e := by omega
  rw [show ((2^(p-1) : Int) : Rat) = binaryScale ((p-1 : Nat) : Int) by
    simp only [binaryScale, Rat.zpow_natCast, Rat.intCast_pow, Rat.intCast_ofNat]]
  rw [← binaryScale_add, he]

private theorem nearestPrecision_nearPower (p : Nat) (e : Int) (x : Rat) (hp : 0 < p)
    (hx : 0 < x) (hlo : binaryScale e - binaryScale (e-p-1) < x)
    (hhi : x < binaryScale e + binaryScale (e-p)) :
    (roundPrecision .nearestEven p x).value = binaryScale e := by
  have hminus : binaryScale (e-1) = (1/2 : Rat)*binaryScale e := by
    rw [← show binaryScale (-1) = (1/2 : Rat) by decide +kernel, ← binaryScale_add]
    congr 1
    omega
  have hplus : binaryScale (e+1) = 2*binaryScale e := by
    rw [binaryScale_add, show binaryScale 1 = (2 : Rat) by rfl, Rat.mul_comm]
  have hmed : binaryScale (e-p) ≤ (1/2 : Rat)*binaryScale e := by
    rw [← hminus]
    exact binaryScale_le _ _ (by omega)
  have hsmall : binaryScale (e-p-1) ≤ (1/2 : Rat)*binaryScale e := by
    rw [← hminus]
    exact binaryScale_le _ _ (by omega)
  by_cases hx' : binaryScale e ≤ x
  · have he : binaryExponent x = e := exponent_of_interval hx hx' (by
      rw [hplus]
      have hp0 := binaryScale_pos e
      grind)
    unfold roundPrecision
    rw [he]
    let step := binaryScale (e+1-p)
    let idx : Int := 2^(p-1)
    have hidx : binaryScale e = (idx : Rat)*step := power_at_grid p e hp
    have hhalf : (1/2 : Rat)*step = binaryScale (e-p) := by
      rw [← show binaryScale (-1) = (1/2 : Rat) by decide +kernel]
      dsimp only [step]
      rw [← binaryScale_add]
      congr 1
      omega
    change (roundGrid .nearestEven step x).value = binaryScale e
    rw [hidx]
    apply nearestGrid_nearPoint step x idx (binaryScale_pos _) (Rat.le_of_lt hx)
    · rw [← hidx, hhalf]
      have := binaryScale_pos (e-p)
      grind
    · rwa [← hidx, hhalf]
  · have hexp : binaryExponent x = e-1 := exponent_of_interval hx (by
      rw [hminus]
      grind) (by
      rw [show e-1+1=e by omega]
      exact Rat.not_le.mp hx')
    unfold roundPrecision
    rw [hexp]
    let step := binaryScale (e-1+1-p)
    let idx : Int := 2^p
    have hidx : binaryScale e = (idx : Rat)*step := by
      have h : ((idx : Rat)) = binaryScale (p : Int) := by
        simp only [idx, binaryScale, Rat.zpow_natCast, Rat.intCast_pow, Rat.intCast_ofNat]
      rw [h]
      dsimp only [step]
      rw [← binaryScale_add]
      congr 1
      omega
    have hhalf : (1/2 : Rat)*step = binaryScale (e-p-1) := by
      rw [← show binaryScale (-1) = (1/2 : Rat) by decide +kernel]
      dsimp only [step]
      rw [← binaryScale_add]
      congr 1
      omega
    change (roundGrid .nearestEven step x).value = binaryScale e
    rw [hidx]
    apply nearestGrid_nearPoint step x idx (binaryScale_pos _) (Rat.le_of_lt hx)
    · rwa [← hidx, hhalf]
    · rw [← hidx, hhalf]
      have := binaryScale_pos (e-p-1)
      have := Rat.not_le.mp hx'
      grind


private theorem powerHalf (e : Int) : (1/2 : Rat)*binaryScale e = binaryScale (e-1) := by
  rw [← show binaryScale (-1) = (1/2 : Rat) by decide +kernel, ← binaryScale_add]
  congr 1
  omega

private theorem nearestPrecision_local (p : Nat) (x : Rat) :
    ((roundPrecision .nearestEven p x).value-x).abs ≤ binaryScale (binaryExponent x - p) := by
  unfold roundPrecision
  have h := nearestGrid_bound (binaryScale (binaryExponent x+1-p)) x (binaryScale_pos _)
  rw [powerHalf] at h
  rwa [show binaryExponent x + 1 - (p : Int) - 1 = binaryExponent x-p by omega] at h

private theorem exponent_lt_power {x : Rat} (hx : 0 < x) {e : Int} (h : x < binaryScale e) :
    binaryExponent x < e := by
  have he := (binaryExponent_bounds x (Rat.ne_of_gt hx)).1
  rw [Rat.abs_of_nonneg (Rat.le_of_lt hx)] at he
  by_cases ht : binaryExponent x < e
  · exact ht
  · have hu := binaryScale_le e (binaryExponent x) (by omega)
    grind

/-- **Source:** Russinoff, Chapter 11, §11.2, Lemma 11.4, second inequality.
**Statement:** When the unrounded correction is within half the limiting
quotient grid spacing, rounding gives a quotient strictly within one full
spacing of the exact quotient.
**Proof:** If the correction remains below the upper binade boundary,
its rounding error adds at most half a spacing. If the correction crosses
that boundary, it rounds back to the boundary point.
**Formalization:** The exponent is zero for a quotient above one and minus
one otherwise, including when numerator equals denominator. -/
theorem quotientRefinement_absolute (p : Nat) (a b q y delta eps : Rat)
    (hp : 0 < p) (ha : 1 ≤ a) (ha' : a < 2) (hb : 1 ≤ b) (hb' : b < 2)
    (hq : (1-(b/a)*q).abs ≤ delta) (hy : (1-b*y).abs ≤ eps)
    (hsmall : delta*eps + binaryScale (-(p : Int))*delta*(1+eps) <
      binaryScale (-(p : Int)-1)) :
    let e : Int := if a > b then 0 else -1
    let r := (roundPrecision .nearestEven p (a-b*q)).value
    let q' := (roundPrecision .nearestEven p (q+r*y)).value
    (q' - a/b).abs < binaryScale (e+1-p) := by
  let e : Int := if a > b then 0 else -1
  let r := (roundPrecision .nearestEven p (a-b*q)).value
  let x := q+r*y
  let Q := a/b
  let cap := binaryScale (e+1)
  let half := binaryScale (e-p)
  have hap : 0 < a := by grind
  have hbp : 0 < b := by grind
  have hu0 : (1/2 : Rat) < Q := by
    apply (Rat.lt_div_iff hbp).mpr
    have h' := Rat.mul_lt_mul_of_pos_left hb' (by decide +kernel : (0 : Rat) < 1/2)
    rw [show (1/2 : Rat)*2 = 1 by decide +kernel] at h'
    grind
  have hQ : Q ≤ cap := by
    have hdiv : b * Q = a := by
      dsimp only [Q]
      rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt hbp)]
    by_cases h : a > b
    · have hd : cap = 2 := by simp only [cap, e, h, ↓reduceIte, Int.zero_add]; rfl
      rw [hd]
      apply Rat.le_of_lt
      apply (Rat.div_lt_iff hbp).mpr
      have := Rat.mul_le_mul_of_nonneg_left hb (by decide : (0 : Rat) ≤ 2)
      grind
    · have hd : cap = 1 := by simp only [cap, e, h, ↓reduceIte]; rfl
      rw [hd]
      apply Rat.le_of_mul_le_mul_left _ hbp
      rw [hdiv, Rat.mul_one]
      exact Rat.not_lt.mp h
  have hQl : 0 < Q := by grind
  have hh : 0 < half := binaryScale_pos _
  have hhalf : half ≤ (1/2 : Rat) := by
    rw [← show binaryScale (-1) = (1/2 : Rat) by decide +kernel]
    apply binaryScale_le
    dsimp only [half, e]
    split <;> omega
  have hc : Q * (b/a) = 1 := by
    dsimp only [Q]
    simp only [Rat.div_def]
    have hA := Rat.mul_inv_cancel a (Rat.ne_of_gt hap)
    have hB := Rat.mul_inv_cancel b (Rat.ne_of_gt hbp)
    grind
  have hd := quotientRefinedRaw (p : Int) a b q y delta eps hap hbp hq hy
  change (1-(b/a)*x).abs ≤ _ at hd
  have hX : (x-Q).abs < half := by
    have he : x-Q = -(1-(b/a)*x)*Q := by grind
    rw [he, abs_mul, Rat.abs_neg, Rat.abs_of_nonneg (Rat.le_of_lt hQl)]
    have h1 := Rat.mul_le_mul_of_nonneg_right hd (Rat.le_of_lt hQl)
    have h2 := Rat.mul_lt_mul_of_pos_right hsmall hQl
    have h3 := Rat.mul_le_mul_of_nonneg_left hQ
      (Rat.le_of_lt (binaryScale_pos (-(p : Int)-1)))
    have hSc : binaryScale (-(p : Int)-1)*cap = half := by
      dsimp only [cap, half]
      rw [← binaryScale_add]
      congr 1
      omega
    rw [hSc] at h3
    grind
  have hBoth := abs_le_bounds.mp (Rat.le_refl (a := (x-Q).abs))
  have hx : 0 < x := by grind
  have hFull : half + half = binaryScale (e+1-p) := by
    rw [show e+1-p = (e-p)+1 by omega, binaryScale_add,
      show binaryScale 1 = (2 : Rat) by rfl]
    dsimp only [half]
    grind
  let z := (roundPrecision .nearestEven p x).value
  change (z-Q).abs < binaryScale (e+1-p)
  rw [← hFull]
  by_cases hxc : x < cap
  · have hExp := exponent_lt_power hx hxc
    have hnear := nearestPrecision_local p x
    have hbound := binaryScale_le (binaryExponent x-p) (e-p) (by omega)
    have hnear' : (z-x).abs ≤ half := Rat.le_trans hnear hbound
    have hTriangle := abs_add_le (z-x) (x-Q)
    have he : z-x+(x-Q) = z-Q := by grind
    rw [he] at hTriangle
    grind
  · have hxc' := Rat.not_lt.mp hxc
    have hlow : binaryScale (e+1) - binaryScale (e+1-p-1) < x := by
      have hp' := binaryScale_pos (e+1-p-1)
      grind
    have hhigh : x < binaryScale (e+1) + binaryScale (e+1-p) := by
      have hl := binaryScale_le (e-p) (e+1-p) (by omega)
      grind
    have hz : z = cap := nearestPrecision_nearPower p (e+1) x hp hx hlow hhigh
    rw [hz, Rat.abs_of_nonneg (by grind : 0 ≤ cap-Q)]
    grind


private theorem normalizedGridIndex (p : Nat) (b : Rat) (hl : 1 ≤ b) (hu : b < 2)
    (hex : precisionExact b p) : ∃ i : Int, b = (i : Rat)*binaryScale (1-p) := by
  have he : binaryExponent b = 0 := exponent_of_interval (by grind) hl hu
  obtain ⟨i, hi⟩ := (precisionExact_iff_grid b p).mp hex
  exact ⟨i, by simpa only [unitExponent, he, Int.zero_add] using hi⟩

private theorem normalized_nextStep (p : Nat) (b : Rat) (hp : 0 < p)
    (hlo : 1 < b) (hhi : b < 2) (hex : precisionExact b p) :
    1 + binaryScale (1-p) ≤ b := by
  obtain ⟨i, hi⟩ := normalizedGridIndex p b (Rat.le_of_lt hlo) hhi hex
  have h1 := power_at_grid p 0 hp
  change (1 : Rat) = _ at h1
  simp only [Int.zero_add] at h1
  let step := binaryScale (1-p)
  have hlt : ((2^(p-1) : Int) : Rat) < (i : Rat) := by
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt (binaryScale_pos (1-p)))
    rwa [← h1, ← hi]
  have hint : (2^(p-1) : Int) + 1 ≤ i := by
    have := Rat.intCast_lt_intCast.mp hlt
    omega
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr hint)
    (Rat.le_of_lt (binaryScale_pos (1-p)))
  rw [Rat.intCast_add, Rat.intCast_one, Rat.add_mul, Rat.one_mul, ← h1, ← hi] at h
  exact h

/-- **Source:** Russinoff, Chapter 11, §11.3, Lemma 11.6.
**Statement:** A sufficiently accurate reciprocal approximation rounds to
relative error strictly below one unit of relative precision, except for
the denominators close to 2 identified by the error margin.
**Proof:** At 1 the approximation rounds to 1. Otherwise its exponent is
at most minus one, giving the tighter absolute rounding bound. Multiply
that bound by the largest allowed denominator and add the unrounded error.
**Formalization:** The parameter `d` is any nonnegative integer whose
scaled value bounds the unrounded error. This lets concrete schedules use
an exact finite case count without a rational ceiling in the theorem. -/
theorem reciprocalRound_awayNearTwo (p : Nat) (b x eps : Rat) (d : Nat)
    (hp : 0 < p) (hb0 : 1 ≤ b) (hb1 : b < 2) (hex : precisionExact b p)
    (herr : (1-b*x).abs ≤ eps) (hsmall : eps < binaryScale (-(p : Int)-1))
    (hD : eps ≤ (d : Rat)*binaryScale (-(2*(p : Int))))
    (haway : b = 1 ∨ b < 2 - (d : Rat)*binaryScale (1-p)) :
    (1-b*(roundPrecision .nearestEven p x).value).abs < binaryScale (-(p : Int)) := by
  let rho := binaryScale (-(p : Int))
  let half := binaryScale (-(p : Int)-1)
  let step := binaryScale (1-p)
  let y := (roundPrecision .nearestEven p x).value
  have hh : 0 < half := binaryScale_pos _
  have hrho : 0 < rho := binaryScale_pos _
  have hbp : 0 < b := by grind
  have hHalf : half ≤ (1/2 : Rat) := by
    rw [← show binaryScale (-1) = (1/2 : Rat) by decide +kernel]
    exact binaryScale_le _ _ (by omega)
  have hStep : half ≤ step := binaryScale_le _ _ (by omega)
  have hBounds := abs_le_bounds.mp herr
  have hx : 0 < x := by
    have hbx : 0 < b*x := by grind
    exact Rat.lt_of_mul_lt_mul_left (by simpa using hbx) (Rat.le_of_lt hbp)
  change (1-b*y).abs < rho
  by_cases hB : b = 1
  · have h0 : (1 - x).abs ≤ eps := by simpa [hB] using herr
    have hs := abs_le_bounds.mp h0
    have hm : binaryScale (0-(p : Int)-1) = half := by simp [half]
    have hn : binaryScale (0-(p : Int)) = rho := by simp [rho]
    have hy : y = 1 := by
      apply nearestPrecision_nearPower p 0 x hp hx
      · rw [hm]
        change 1-half < x
        grind
      · rw [hn]
        have ht : half ≤ rho := binaryScale_le _ _ (by omega)
        change x < 1+rho
        grind
    rw [hB, hy, Rat.mul_one, Rat.sub_self, Rat.abs_zero]
    exact hrho
  · have haway := haway.resolve_left hB
    have hbL : 1 < b := Rat.lt_of_le_of_ne hb0 (Ne.symm hB)
    have hstep := normalized_nextStep p b hp hbL hb1 hex
    have hbX : b*x < b := by change 1+step ≤ b at hstep; grind
    have hx1 : x < 1 := Rat.lt_of_mul_lt_mul_left (by simpa using hbX) (Rat.le_of_lt hbp)
    have hxExp : binaryExponent x < 0 := exponent_lt_power hx hx1
    have hr := nearestPrecision_local p x
    change (y-x).abs ≤ _ at hr
    have hl : (y-x).abs ≤ half := Rat.le_trans hr (binaryScale_le _ _ (by omega))
    have hRound : (b*(y-x)).abs ≤ b*half := by
      rw [abs_mul, Rat.abs_of_nonneg (Rat.le_of_lt hbp)]
      exact Rat.mul_le_mul_of_nonneg_left hl (Rat.le_of_lt hbp)
    have hbudget : eps + b*half < rho := by
      have hpre := Rat.mul_lt_mul_of_pos_right haway hh
      have h2 : 2*half = rho := by
        dsimp only [half, rho]
        rw [← show binaryScale 1 = (2 : Rat) by rfl, ← binaryScale_add]
        congr 1
        omega
      have hStepMul : step * half = binaryScale (-(2*(p : Int))) := by
        dsimp only [step, half]
        rw [← binaryScale_add]
        congr 1
        omega
      have he : (2 - (d : Rat)*step)*half =
          rho - (d : Rat)*binaryScale (-(2*(p : Int))) := by
        rw [← hStepMul, ← h2]
        grind
      change b*half < (2-(d : Rat)*step)*half at hpre
      rw [he] at hpre
      grind
    have he : 1-b*y = (1-b*x) + -(b*(y-x)) := by grind
    rw [he]
    apply Std.lt_of_le_of_lt (abs_add_le _ _)
    rw [Rat.abs_neg]
    grind


/-- **Source:** Russinoff, Chapter 11, §11.3, exceptional denominators in Lemma 11.6.
**Statement:** A normalized precision-exact denominator close to two is one
of the last finitely many grid points below two.
**Proof:** Compare the integer grid indices of the denominator and of two.
**Formalization:** Number the excluded points from zero so the corresponding
gap is `k + 1` steps. The previous theorem handles numbers below the
exceptional interval. -/
theorem normalized_denominator_cases (p d : Nat) (b : Rat)
    (hp : 0 < p) (hb0 : 1 ≤ b) (hb1 : b < 2) (hex : precisionExact b p) :
    b < 2 - (d : Rat)*binaryScale (1-p) ∨
      ∃ k : Nat, k < d ∧ b = 2 - ((k+1 : Nat) : Rat)*binaryScale (1-p) := by
  by_cases h : b < 2 - (d : Rat)*binaryScale (1-p)
  · exact Or.inl h
  · right
    let step := binaryScale (1-p)
    let top : Int := 2 * 2^(p-1)
    have hs := binaryScale_pos (1-p)
    have htop : (2 : Rat) = (top : Rat)*step := by
      have h1 := power_at_grid p 0 hp
      change (1 : Rat) = _ at h1
      simp only [Int.zero_add] at h1
      rw [show (2 : Rat) = 2*1 by decide +kernel, h1]
      simp only [top, Rat.intCast_mul, Rat.intCast_ofNat, Rat.mul_assoc]
      rfl
    obtain ⟨i, hi⟩ := normalizedGridIndex p b hb0 hb1 hex
    have hlt : i < top := by
      apply Rat.intCast_lt_intCast.mp
      apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hs)
      change (i : Rat)*step < (top : Rat)*step
      rwa [← hi, ← htop]
    have hh : 2 - (d : Rat)*step ≤ b := Rat.not_lt.mp h
    have hab : ((top - (d : Int) : Int) : Rat)*step ≤ (i : Rat)*step := by
      have he : ((top - (d : Int) : Int) : Rat)*step = 2 - (d : Rat)*step := by
        rw [Rat.intCast_sub, Rat.intCast_natCast, htop]
        grind
      rwa [he, ← hi]
    have hge : top - (d : Int) ≤ i := by
      exact Rat.intCast_le_intCast.mp (Rat.le_of_mul_le_mul_right hab hs)
    let k := (top - i - 1).toNat
    have hk : k < d := by dsimp only [k]; omega
    have hk' : i + ((k+1 : Nat) : Int) = top := by dsimp only [k]; omega
    refine ⟨k, hk, ?_⟩
    have hk'' : (i : Rat) + ((k+1 : Nat) : Rat) = (top : Rat) := by
      rw [← Rat.intCast_natCast, ← Rat.intCast_add, hk']
    rw [hi, htop]
    grind

private theorem normalizedTruncation24 (b : Rat) (hb0 : 1 ≤ b) (hb1 : b < 2) :
    let b0 := (roundPrecision .towardZero 24 b).value
    1 ≤ b0 ∧ b0 ≤ b ∧ b - b0 < (1/2^23 : Rat) ∧ precisionExact b0 24 := by
  have he : binaryExponent b = 0 := exponent_of_interval (by grind) hb0 hb1
  let step := binaryScale (-23)
  have hstep : step = (1/2^23 : Rat) := by decide +kernel
  have hpos : 0 < step := binaryScale_pos (-23)
  let i := (b/step).floor
  let b0 := (roundPrecision .towardZero 24 b).value
  have h0 : b0 = (i : Rat)*step := by
    have hn : ¬ b < 0 := by grind
    simp only [b0, roundPrecision, he, roundGrid, hn, decide_false, Bool.false_eq_true,
      ↓reduceIte, roundIncrement, Bool.toNat_false, Int.natCast_zero, Int.add_zero]
    rfl
  have hlo := Rat.floor_le (b/step)
  have hhi := Rat.lt_floor_add_one (b/step)
  have hLo := Rat.mul_le_mul_of_nonneg_right hlo (Rat.le_of_lt hpos)
  have hHi := Rat.mul_lt_mul_of_pos_right hhi hpos
  simp only [Rat.div_mul_cancel (Rat.ne_of_gt hpos)] at hLo hHi
  change (i : Rat)*step ≤ b at hLo
  change b < ((i+1 : Int) : Rat)*step at hHi
  have hl : 1 ≤ b0 := by
    have hi : (2^23 : Int) ≤ i := Rat.le_floor_iff.mpr (by
      apply Rat.le_of_mul_le_mul_right _ hpos
      rw [Rat.div_mul_cancel (Rat.ne_of_gt hpos),
        show ((2^23 : Int) : Rat)*step = 1 by decide +kernel]
      exact hb0)
    rw [h0, ← show ((2^23 : Int) : Rat)*step = 1 by decide +kernel]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr hi) (Rat.le_of_lt hpos)
  have hu : b0 ≤ b := by rwa [← h0] at hLo
  have hupper : b0 < 2 := Std.lt_of_le_of_lt hu hb1
  have he0 : binaryExponent b0 = 0 := exponent_of_interval (by grind) hl hupper
  have hex : precisionExact b0 24 := by
    apply (precisionExact_iff_grid b0 24).mpr
    refine ⟨i, ?_⟩
    rw [unitExponent, he0]
    exact h0
  refine ⟨hl, hu, ?_, hex⟩
  simp only [Rat.intCast_add, Rat.intCast_one, Rat.add_mul, Rat.one_mul] at hHi
  rw [← h0] at hHi
  change b-b0 < (1/2^23 : Rat)
  apply Rat.sub_lt_iff.mpr
  rw [Rat.add_comm, ← hstep]
  exact hHi

/-- **Source:** Russinoff, Chapter 11, §11.4, Lemma 11.8.
**Statement:** The reciprocal table seed for a denominator truncated to
24 significant bits has relative error at most two to the power minus 22
against the original denominator.
**Proof:** Use the verified reciprocal bound for the truncated denominator.
The truncation changes the denominator by less than one 24-bit grid step,
and the seed is at most one.
**Formalization:** This estimate only needs the original denominator to be
normalized. Exactness at 53 bits is used elsewhere in the double schedule. -/
theorem truncatedReciprocal_error (b : Rat) (hb0 : 1 ≤ b) (hb1 : b < 2) :
    let b0 := (roundPrecision .towardZero 24 b).value
    (1-b*rcp24 b0).abs ≤ (1/2^22 : Rat) := by
  let b0 := (roundPrecision .towardZero 24 b).value
  obtain ⟨h0, h1, h2, hex⟩ := normalizedTruncation24 b hb0 hb1
  change 1 ≤ b0 at h0
  change b0 ≤ b at h1
  change b-b0 < (1/2^23 : Rat) at h2
  obtain ⟨hy, hY, he⟩ := rcp24_correct b0 h0 (by grind) hex
  let y := rcp24 b0
  change (1-b*y).abs ≤ (1/2^22 : Rat)
  have hsplit : 1-b*y = (1-b0*y) + -((b-b0)*y) := by grind
  rw [hsplit]
  apply Rat.le_trans (abs_add_le _ _)
  rw [Rat.abs_neg, abs_mul, Rat.abs_of_nonneg (by grind : 0 ≤ b-b0),
    Rat.abs_of_nonneg (by grind : 0 ≤ y)]
  have hRound : (b-b0)*y ≤ (1/2^23 : Rat) := by
    have := Rat.mul_le_mul_of_nonneg_left hY (by grind : 0 ≤ b-b0)
    rw [Rat.mul_one] at this
    grind
  have hpow : (1/2^23 : Rat) + 1/2^23 = 1/2^22 := by decide +kernel
  grind

end FormalArithmetic.Div
