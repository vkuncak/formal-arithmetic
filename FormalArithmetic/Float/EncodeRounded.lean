import FormalArithmetic.Float.Format
import FormalArithmetic.Div.RoundPrecisionExact

/-!
# Encoding rounded results

An instruction must return a bit pattern. Once rounding has selected
a value, can we always find exponent and significand fields that
decode to it? For an in-range normal value, the leading bit of the
magnitude locates the exponent. A subnormal value counts steps of
fixed size. These two encodings meet when a tiny input rounds up to
the smallest normal. The encoder theorems cover this boundary and
give the instruction models a word for every in-range rounded result.
-/

set_option autoImplicit false

namespace FormalArithmetic.Float

/-- **Source:** Russinoff §5.2, upper finite endpoint.
**Definition:** The greatest normal magnitude of the format.
**Rationale:** Its coefficient has all precision bits set in the highest finite binade.
**Formalization:** The coefficient and exponent form an exact rational. -/
def largestFinite (f : Format) : Rat :=
  ((2^f.precision-1 : Nat) : Rat)*binaryScale ((f.bias : Int)+1-f.precision)

private theorem natScale (n : Nat) : binaryScale (n : Int) = ((2^n : Nat) : Rat) := by
  simp [binaryScale,Rat.zpow_natCast,Rat.natCast_pow]

private theorem smallerExponent (f : Format) (x : Rat) (nz : x ≠ 0)
    (lo : binaryScale (1-(f.bias : Int)) ≤ x.abs) : 1 ≤ binaryExponent x + f.bias := by
  by_cases good : 1 ≤ binaryExponent x + f.bias
  · exact good
  · have h := binaryScale_le (binaryExponent x+1) (1-(f.bias : Int)) (by omega)
    exact False.elim ((Rat.not_lt.mpr (Rat.le_trans h lo)) (binaryExponent_bounds x nz).2)

private theorem absRoundGrid (m : RoundingMode) (step x : Rat) (pos : 0 < step) :
    ∃ i : Int, 0 ≤ i ∧
      ((i = (x.abs/step).floor) ∨ (i = (x.abs/step).floor+1)) ∧
      (roundGrid m step x).value.abs = (i : Rat)*step ∧
      (roundGrid m step x).value = (if x < 0 then -(i : Rat) else (i : Rat))*step := by
  let n := (x.abs/step).floor
  have hn : 0 ≤ n := Rat.le_floor_iff.mpr
    (Rat.mul_nonneg Rat.abs_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)))
  let negative := decide (x < 0)
  let mag := if negative then -x else x
  have ha : mag = x.abs := by
    by_cases hx : x < 0
    · simp [mag,negative,hx,Rat.abs_of_nonpos (Rat.le_of_lt hx)]
    · simp [mag,negative,hx,Rat.abs_of_nonneg (Rat.not_lt.mp hx)]
  let fraction := x.abs/step - (n : Rat)
  let gs := guardSticky fraction
  let inc := roundIncrement m negative (decide (n%2=1)) gs.1 gs.2
  let i := n+(inc.toNat : Int)
  have z : 0 ≤ i := by dsimp [i]; omega
  have p : 0 ≤ (i : Rat)*step := Rat.mul_nonneg (Rat.intCast_le_intCast.mpr z) (Rat.le_of_lt pos)
  have eq : (roundGrid m step x).value = if negative then -((i : Rat)*step) else (i : Rat)*step := by
    have hmag : (if decide (x<0) then -x else x) = x.abs := ha
    simp only [roundGrid,hmag]
    rfl
  refine ⟨i,z,?_,?_,?_⟩
  · cases h : inc <;> simp [i, h, n]
  · by_cases hx : x < 0
    · have neg : negative=true := by simp [negative,hx]
      rw [eq,neg]
      simp [Rat.abs_of_nonpos (by grind : -((i : Rat)*step) ≤ 0)]
    · have neg : negative=false := by simp [negative,hx]
      rw [eq,neg]
      simp [Rat.abs_of_nonneg p]
  · rw [eq]
    by_cases hx : x < 0 <;> simp [negative,hx,Rat.neg_mul]

/-- **Source:** Russinoff §6.5, neighboring grid points.
**Statement:** If a nonnegative grid point is below the exact magnitude, it is also below the rounded magnitude.
**Proof:** Its index is at most the floor of the scaled magnitude.
**Formalization:** The bound applies to all rounding modes and either sign. -/
theorem roundGrid_abs_lower (m : RoundingMode) (x step : Rat) (pos : 0<step)
    (i : Int) (lo : (i : Rat)*step ≤ x.abs) : (i : Rat)*step ≤ (roundGrid m step x).value.abs := by
  obtain ⟨j,_,jchoice,eq,_⟩ := absRoundGrid m step x pos
  have bound : i ≤ (x.abs/step).floor := Rat.le_floor_iff.mpr (Rat.not_lt.mp fun l => (Rat.not_lt.mpr lo) ((Rat.div_lt_iff pos).mp l))
  rw [eq]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega : i ≤ j)) (Rat.le_of_lt pos)

/-- **Source:** Russinoff §6.5, neighboring grid points.
**Statement:** If the exact magnitude is strictly below a grid point, the rounded magnitude is at most that grid point.
**Proof:** The scaled floor is strictly below the supplied index and rounding can add one.
**Formalization:** This is the boundary estimate used for rounding a tiny number. -/
theorem roundGrid_abs_upper (m : RoundingMode) (x step : Rat) (pos : 0<step)
    (i : Int) (hi : x.abs < (i : Rat)*step) : (roundGrid m step x).value.abs ≤ (i : Rat)*step := by
  obtain ⟨j,_,jchoice,eq,_⟩ := absRoundGrid m step x pos
  have bound : (x.abs/step).floor < i := Rat.floor_lt_iff.mpr ((Rat.div_lt_iff pos).mpr hi)
  rw [eq]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega : j ≤ i)) (Rat.le_of_lt pos)

/-- **Source:** Russinoff §6.5, exactness on the rounding grid.
**Statement:** The signed rounded value is an integral multiple of the step.
**Proof:** Attach the input sign to the final magnitude index.
**Formalization:** The result includes zero and negative grid values. -/
theorem roundGrid_value_onGrid (m : RoundingMode) (step x : Rat) (pos : 0<step) :
    ∃ i : Int, (roundGrid m step x).value = (i : Rat)*step := by
  obtain ⟨i,_,_,_,eq⟩ := absRoundGrid m step x pos
  by_cases h : x < 0
  · exact ⟨-i,by simpa [h,Rat.intCast_neg] using eq⟩
  · exact ⟨i,by simpa [h] using eq⟩

/-- **Source:** Russinoff §5.2, highest finite binade.
**Statement:** The largest finite value lies strictly below the next binary power.
**Proof:** The coefficient is one less than the coefficient of that power.
**Formalization:** This identifies a sufficient overflow threshold. -/
theorem largestFinite_lt_next (f : Format) : largestFinite f < binaryScale ((f.bias : Int)+1) := by
  let u := (f.bias : Int)+1-f.precision
  rw [show (f.bias : Int)+1 = (f.precision : Int)+u by dsimp [u]; omega, binaryScale_add,natScale]
  apply Rat.mul_lt_mul_of_pos_right _ (binaryScale_pos _)
  exact Rat.natCast_lt_natCast.mpr (by have := Nat.two_pow_pos f.precision; omega)

private theorem largerExponent (f : Format) (x : Rat) (nz : x≠0)
    (cap : x.abs ≤ largestFinite f) : binaryExponent x ≤ f.bias := by
  by_cases good : binaryExponent x ≤ f.bias
  · exact good
  · have hp := binaryScale_le ((f.bias : Int)+1) (binaryExponent x) (by omega)
    have tot := Rat.le_trans hp (Rat.le_trans (binaryExponent_bounds x nz).1 cap)
    exact False.elim ((Rat.not_lt.mpr tot) (largestFinite_lt_next f))

/-- **Source:** Russinoff §5.2, normal finite encoding.
**Statement:** Any precision-exact value between the two normal bounds encodes.
**Proof:** Its magnitude bounds force the exponent into the representable interval.
**Formalization:** Zero cannot meet the strictly positive lower bound. -/
theorem encodeFinite_of_normalRange (f : Format) (z : Bool) (x : Rat)
    (ex : precisionExact x f.precision)
    (lo : binaryScale (1-(f.bias : Int)) ≤ x.abs) (hi : x.abs ≤ largestFinite f) :
    ∃ fields, encodeFinite f z x = some fields := by
  have nz : x≠0 := by
    intro h
    subst x
    have pos := binaryScale_pos (1-(f.bias : Int))
    simp at lo
    exact (Rat.not_lt.mpr lo) pos
  exact encodeFinite_of_precisionExact f z x nz ex (smallerExponent f x nz lo) (largerExponent f x nz hi)

/-- **Source:** Russinoff §§6.1–6.5, normal rounding interval.
**Statement:** The magnitude after precision rounding remains at or above the
smallest power of two in the input binade.
**Proof:** This power is a grid point and rounding keeps at least its index.
**Formalization:** The bound holds for each mode, including directed rounding. -/
theorem roundPrecision_abs_base (m : RoundingMode) (p : Nat) (hp : 0<p) (x : Rat) (nz : x≠0) :
    binaryScale (binaryExponent x) ≤ (roundPrecision m p x).value.abs := by
  let e := binaryExponent x
  let u : Int := e+1-p
  have base : binaryScale e = ((2^(p-1) : Nat) : Rat)*binaryScale u := by
    rw [show e = ((p-1 : Nat) : Int)+u by dsimp [u]; omega, binaryScale_add,natScale]
  have bound := (binaryExponent_bounds x nz).1
  change binaryScale e ≤ x.abs at bound
  change binaryScale e ≤ (roundGrid m (binaryScale u) x).value.abs
  rw [base] at bound ⊢
  exact roundGrid_abs_lower m x _ (binaryScale_pos u) (2^(p-1):Nat) bound

/-- **Source:** Russinoff §§5.2 and 6.5, normal rounding result.
**Statement:** An in-range rounded value of a normal magnitude encodes,
also when arithmetic precision is smaller than the storage precision.
**Proof:** Rounding is exact at its target precision. The lowest index of the
input binade is retained by every rounding mode.
**Formalization:** The upper range is an assumption so overflow can be handled separately. -/
theorem encode_roundPrecision_of_inRange (f : Format) (p : Nat) (hp : 0<p) (wide : p≤f.precision)
    (m : RoundingMode) (z : Bool) (x : Rat) (low : binaryScale (1-(f.bias : Int)) ≤ x.abs)
    (hi : (roundPrecision m p x).value.abs ≤ largestFinite f) :
    ∃ fields, encodeFinite f z (roundPrecision m p x).value = some fields := by
  have nz : x≠0 := by
    intro h
    subst x
    have pos := binaryScale_pos (1-(f.bias : Int))
    simp at low
    exact (Rat.not_lt.mpr low) pos
  apply encodeFinite_of_normalRange f z _ (precisionExact_mono _ wide (FormalArithmetic.Div.roundPrecision_output_exact m p hp x)) _ hi
  have norm := binaryScale_le (1-(f.bias : Int)) (binaryExponent x)
    (by have := smallerExponent f x nz low; omega)
  exact Rat.le_trans norm (roundPrecision_abs_base m p hp x nz)

/-- **Source:** Russinoff §6.4, tiny finite rounding result.
**Statement:** A tiny value rounded on the subnormal grid always encodes.
**Proof:** The smallest normal is a grid point and bounds the rounded magnitude.
**Formalization:** A value reaching the boundary uses the smallest normal encoding. -/
theorem encode_roundDenormal (f : Format) (m : RoundingMode) (z : Bool) (x : Rat)
    (tiny : x.abs < binaryScale (1-(f.bias : Int))) :
    ∃ fields, encodeFinite f z (roundDenormal m f.precision (1-(f.bias : Int)) x).value = some fields := by
  let u : Int := 2-f.precision-f.bias
  have base : binaryScale (1-(f.bias : Int)) =
      ((2^(f.precision-1) : Nat) : Rat)*binaryScale u := by
    have := f.precision_ge
    rw [show (1 : Int)-f.bias=((f.precision-1 : Nat):Int)+u by dsimp [u]; omega,
      binaryScale_add,natScale]
  have eq : roundDenormal m f.precision (1-(f.bias : Int)) x = roundGrid m (binaryScale u) x := by
    unfold roundDenormal
    rw [show 1-(f.bias : Int)+1-f.precision=u by dsimp [u]; omega]
  rw [eq]
  apply encodeFinite_of_smallGrid f z
  · rw [base]
    rw [base] at tiny
    exact roundGrid_abs_upper m x _ (binaryScale_pos u) (2^(f.precision-1):Nat) tiny
  · exact roundGrid_value_onGrid m _ x (binaryScale_pos u)

/-- **Source:** Russinoff §§4.1–4.2, binary scaling.
**Statement:** Scaling by a positive power of two changes the unsigned magnitude by the same factor.
**Proof:** Split on the input sign and use positivity of the power.
**Formalization:** The exponent can be negative. -/
theorem abs_mul_binaryScale (x : Rat) (k : Int) :
    (x * binaryScale k).abs = x.abs * binaryScale k := by
  by_cases h : 0≤x
  · rw [Rat.abs_of_nonneg h, Rat.abs_of_nonneg (Rat.mul_nonneg h (Rat.le_of_lt (binaryScale_pos k)))]
  · have hn : x≤0 := Rat.le_of_lt (Rat.not_le.mp h)
    have prod : x*binaryScale k ≤ 0 :=
      Rat.le_of_lt ((Rat.mul_neg_iff_of_pos_right (binaryScale_pos k)).mpr (Rat.not_le.mp h))
    rw [Rat.abs_of_nonpos hn,Rat.abs_of_nonpos prod,Rat.neg_mul]

/-- **Source:** Russinoff §§4.1–4.2, scaling normalized values.
**Statement:** Multiplication by a power of two adds its exponent to the binary exponent.
**Proof:** Multiply the two binade inequalities by the same positive scale.
**Formalization:** Zero is handled outside the normalization identity. -/
theorem binaryExponent_scale (x : Rat) (nz : x≠0) (k : Int) :
    binaryExponent (x*binaryScale k) = binaryExponent x + k := by
  let y := x*binaryScale k
  have xnz : x.abs≠0 := fun q => nz (Rat.abs_eq_zero_iff.mp q)
  have xPos : 0<x.abs := by have h : 0≤x.abs := Rat.abs_nonneg; grind
  have yPos : 0<y.abs := by
    rw [show y.abs = x.abs*binaryScale k from abs_mul_binaryScale x k]
    exact Rat.mul_pos xPos (binaryScale_pos _)
  have eabs : binaryExponent y.abs = binaryExponent y := by
    simp [binaryExponent,Rat.abs_eq_zero_iff,Rat.abs_of_nonneg (Rat.abs_nonneg : 0≤y.abs)]
  obtain ⟨lo,hi⟩ := binaryExponent_bounds x nz
  rw [← eabs]
  apply exponent_of_interval yPos
  · rw [binaryScale_add,show y.abs = x.abs*binaryScale k from abs_mul_binaryScale x k]
    exact Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt (binaryScale_pos k))
  · rw [show binaryExponent x+k+1=binaryExponent x+1+k by omega,binaryScale_add,
      show y.abs = x.abs*binaryScale k from abs_mul_binaryScale x k]
    exact Rat.mul_lt_mul_of_pos_right hi (binaryScale_pos k)

/-- **Source:** Russinoff §§4.2 and 13.4, exact exponent adjustment.
**Statement:** Exact significand precision survives a power-of-two shift.
**Proof:** The coefficient stays the same as the input's binary grid shifts.
**Formalization:** This includes the wrapped-exponent x87 range results. -/
theorem precisionExact_scale (x : Rat) (p : Nat) (h : precisionExact x p) (k : Int) :
    precisionExact (x*binaryScale k) p := by
  by_cases z : x=0
  · simpa [z] using h
  obtain ⟨i,eq⟩ := (precisionExact_iff_grid x p).mp h
  apply (precisionExact_iff_grid ..).mpr
  refine ⟨i,?_⟩
  rw [show unitExponent (x*binaryScale k) p=unitExponent x p+k by
    unfold unitExponent
    rw [binaryExponent_scale x z k]
    omega,binaryScale_add,← Rat.mul_assoc]
  exact congrArg (· * binaryScale k) eq

/-- **Source:** Russinoff §§6.4–6.5, first rounding interval.
**Statement:** A positive magnitude below half a grid unit has retained
coefficient zero, guard false, and sticky true.
**Proof:** Division by the grid unit places the fraction strictly between zero and one half.
**Formalization:** The selected bit and its sign give the complete rounded value and inexact flag. -/
theorem roundGrid_small (m : RoundingMode) (step x : Rat)
    (pos : 0 < step) (nz : x≠0) (tiny : x.abs < step/2) :
    roundGrid m step x =
      let negative := decide (x<0)
      let magnitude := if roundIncrement m negative false false true then step else 0
      ⟨if negative then -magnitude else magnitude,true⟩ := by
  have hmag : (if decide (x<0) then -x else x) = x.abs := by
    by_cases h : x < 0
    · simp [h,Rat.abs_of_nonpos (Rat.le_of_lt h)]
    · simp [h,Rat.abs_of_nonneg (Rat.not_lt.mp h)]
  let t := x.abs / step
  have xp : 0 < x.abs := by
    have h : x.abs ≠ 0 := fun h => nz (Rat.abs_eq_zero_iff.mp h)
    have lo : 0≤x.abs := Rat.abs_nonneg
    grind
  have tp : 0 < t := Rat.mul_pos xp (Rat.inv_pos.mpr pos)
  have th : t < 1/2 := by
    apply (Rat.div_lt_iff pos).mpr
    have e : (1/2:Rat)*step=step/2 := by rw [Rat.div_def,Rat.one_mul,Rat.div_def,Rat.mul_comm]
    rwa [e]
  have fl : t.floor=0 := by
    have h₁ : 0 ≤ t.floor := Rat.le_floor_iff.mpr (Rat.le_of_lt tp)
    have h₂ : t.floor < 1 := Rat.floor_lt_iff.mpr (by grind)
    omega
  have g : guardSticky t = (false,true) := by
    simp [guardSticky,Rat.not_le.mpr th,Rat.ne_of_gt tp]
  simp only [roundGrid,hmag,show (x.abs/step)=t from rfl,fl,Rat.intCast_zero]
  rw [show t-0=t by rw [Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero],g]
  cases h : roundIncrement m (decide (x<0)) false false true <;> simp [h]

end FormalArithmetic.Float
