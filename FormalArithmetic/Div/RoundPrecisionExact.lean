import FormalArithmetic.Float.PrecisionRounding

/-!
# Exactness of a rounded precision result

A correction may safely use an intermediate result as a $p$-bit input
only if rounding really produced a $p$-bit number. The delicate case
is a carry at the top of a binade. The rounded significand index is at
most $2^p$. At equality, halve the index and double its place to keep
the same value. Smaller indices already fit. This reasoning covers
the supported rounding modes and both signs.

## A carry can change the scale

At precision four, round $31/16$ to nearest-even. On the grid of
spacing $1/8$ this is exactly halfway between index 15 and index
16. The even index is 16, which would need a fifth bit at that scale.
The value is also exactly 2. At 2 the new spacing is $1/4$, so index
8 represents it with four bits. The carry goes into the exponent.

`roundPrecision_output_exact` makes this argument for every supported
mode and signed input at positive precision. The division schedules
use it for the intermediate rounded quotient, since the final correction
of Russinoff Lemma 11.3 assumes the starting quotient is already exact
at the target precision.
-/

namespace FormalArithmetic.Div
open FormalArithmetic.Float

private theorem exact_zero (p : Nat) : precisionExact 0 p := by
  apply (precisionExact_iff_grid ..).mpr; exact ⟨0, by grind⟩

private theorem refine_grid {v : Rat} {a b i : Int} (w : v = (i : Rat)*binaryScale a) (h : b ≤ a) :
    ∃ j : Int, v = (j : Rat)*binaryScale b := by
  let n := (a-b).toNat
  have e : a = (n : Int)+b := by dsimp [n]; omega
  refine ⟨i*(2^n : Int), ?_⟩
  rw [w, e, binaryScale_add, Rat.intCast_mul, Rat.intCast_pow]
  change _ = _
  rw [binaryScale, Rat.zpow_natCast]
  grind

/-- **Source:** Russinoff, Chapter 6, exactness of precision-rounded results.
**Statement:** The output value has the requested significand precision for every nonzero
precision and every rounding mode.
**Proof:** A rounded magnitude is a neighboring grid index. Its upper limit is $2^p$.
At that endpoint a carry doubles the spacing and halves the index. Smaller magnitudes
remain exact on their own local grid.
**Formalization:** Signed rational inputs and a zero result use the chapter's total operations. -/
theorem roundPrecision_output_exact (mode : RoundingMode) (p : Nat) (hp : 0 < p) (x : Rat) :
    precisionExact (roundPrecision mode p x).value p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  let e := binaryExponent x
  let u := binaryScale (e+1-((n+1 : Nat) : Int))
  let H : Int := 2^n
  let T : Int := 2*H
  let z := (roundPrecision mode (n+1 : Nat) x).value
  have hu : 0 < u := binaryScale_pos _
  have hH : binaryScale (n : Int) = (H : Rat) := by
    dsimp [H,binaryScale]; rw [Rat.zpow_natCast,Rat.intCast_pow]; rfl
  have base : binaryScale e = (H : Rat)*u := by
    dsimp [u]
    rw [← hH,← binaryScale_add]
    congr 1; omega
  have cap : binaryScale (e+1) = (T : Rat)*u := by
    have two : binaryScale 1 = 2 := by decide +kernel
    rw [binaryScale_add,two,base]
    dsimp [T]; simp only [Rat.intCast_mul]; grind
  by_cases x0 : x = 0
  · subst x
    have he := roundPrecision_onGrid mode ((n+1 : Nat) : Int) 0 0 (by grind)
    rw [he]; exact exact_zero _
  have xb := (binaryExponent_bounds x x0).2
  change x.abs < binaryScale (e+1) at xb
  let f := (x.abs/u).floor
  have fh : f < T := Rat.floor_lt_iff.mpr ((Rat.div_lt_iff hu).mpr (by rw [← cap]; exact xb))
  have fl : 0 ≤ f := Rat.le_floor_iff.mpr (by
    have h := (Rat.abs_nonneg : 0 ≤ x.abs)
    have hh := Rat.mul_nonneg h (Rat.le_of_lt (Rat.inv_pos.mpr hu))
    change 0 ≤ x.abs/u
    exact hh)
  have endpoints := roundGrid_endpoints mode u x
  change precisionExact z (n+1)
  have existsIdx : ∃ i : Int, -T ≤ i ∧ i ≤ T ∧ z = (i : Rat)*u := by
    by_cases neg : x < 0
    · simp only [neg, decide_true, ite_true] at endpoints
      have a := Rat.abs_of_nonpos (Rat.le_of_lt neg)
      change _ = -(((-x/u).floor : Rat)*u) ∨ _ = -((((-x/u).floor+1 : Int) : Rat)*u) at endpoints
      rw [← a] at endpoints
      rcases endpoints with h|h
      · exact ⟨-f, by omega, by omega, by change (roundGrid mode u x).value = _; rw [h]; simp [f,Rat.neg_mul]⟩
      · exact ⟨-(f+1), by omega, by omega, by change (roundGrid mode u x).value = _; rw [h]; simp [f,Rat.neg_mul]⟩
    · simp only [neg, decide_false, Bool.false_eq_true, ite_false] at endpoints
      have a := Rat.abs_of_nonneg (Rat.not_lt.mp neg)
      change _ = ((x/u).floor : Rat)*u ∨ _ = (((x/u).floor+1 : Int) : Rat)*u at endpoints
      have eqf : (x/u).floor = f := by dsimp [f]; rw [a]
      rw [eqf] at endpoints
      rcases endpoints with h|h
      · exact ⟨f, by omega, by omega,h⟩
      · exact ⟨f+1,by omega,by omega,h⟩
  obtain ⟨i,lo,hi,zi⟩ := existsIdx
  by_cases zero : z = 0
  · rw [zero]; exact exact_zero _
  by_cases below : binaryExponent z ≤ e
  · apply (precisionExact_iff_grid ..).mpr
    exact refine_grid zi (by dsimp [unitExponent]; omega)
  have bound := (binaryExponent_bounds z zero).1
  have lower := binaryScale_le (e+1) (binaryExponent z) (by omega)
  have il := Rat.intCast_le_intCast.mpr lo
  have ih := Rat.intCast_le_intCast.mpr hi
  simp only [Rat.intCast_neg] at il
  have wl := Rat.mul_le_mul_of_nonneg_right il (Rat.le_of_lt hu)
  have wh := Rat.mul_le_mul_of_nonneg_right ih (Rat.le_of_lt hu)
  have zzAbs : z.abs = binaryScale (e+1) := by
    rw [cap] at *
    by_cases hz : 0 ≤ z
    · rw [Rat.abs_of_nonneg hz] at *; grind
    · rw [Rat.abs_of_nonpos (by grind : z ≤ 0)] at *; grind
  have ez : binaryExponent z = e+1 := by
    by_cases al : e+1 < binaryExponent z
    · have big := binaryScale_le ((e+1)+1) (binaryExponent z) (by omega)
      have dbl : binaryScale ((e+1)+1) = binaryScale (e+1)*2 := by rw [binaryScale_add]; rfl
      rw [dbl] at big
      rw [zzAbs] at bound
      have pos := binaryScale_pos (e+1)
      grind
    · omega
  have unit : binaryScale (unitExponent z (n+1)) = u*2 := by
    dsimp [unitExponent,u]; rw [ez]
    rw [show (e+1+1-((n : Int)+1)) = (e+1-((n : Int)+1))+1 by omega,binaryScale_add]
    rfl
  apply (precisionExact_iff_grid ..).mpr
  rw [unit]
  rw [cap] at zzAbs
  have doubleT : (T : Rat) = 2*(H : Rat) := by dsimp [T]; simp
  by_cases hz : 0 ≤ z
  · rw [Rat.abs_of_nonneg hz,doubleT] at zzAbs
    exact ⟨H, by grind⟩
  · rw [Rat.abs_of_nonpos (by grind : z ≤ 0),doubleT] at zzAbs
    exact ⟨-H,by rw [Rat.intCast_neg]; grind⟩

end FormalArithmetic.Div
