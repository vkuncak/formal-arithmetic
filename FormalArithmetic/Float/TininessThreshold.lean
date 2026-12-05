import FormalArithmetic.Float.PrecisionRounding
import Init.Omega

/-!
# Predicting tininess from a boundary

A tiny input can round up to the smallest normal. To predict that
crossing, an exception detector can compare the unrounded magnitude
with a single threshold. Its position depends on the rounding mode.
For rounding toward zero, an input below the boundary stays below it.
For rounding away from zero, the magnitude reaches the boundary
precisely when it lies strictly above the previous grid point. Nearest rounding reaches the boundary at the midpoint
between that previous point and the boundary, inclusive when the boundary's
grid index is even.

These tests need only the input magnitude. In the top binade below the
smallest normal, using the denormal grid gives the denormal result's test.
Using the finer unrestricted-precision grid gives the after-rounding test.

## Comparing with the previous point or midpoint

Write $B$ for the smallest normal magnitude and $u$ for the grid
step. The previous point is $B-u$. Outward rounding reaches $B$
just above that point. Nearest rounding reaches it at or above
$B-u/2$ when the normal boundary has an even index. Inward and odd
rounding of inputs below an even boundary leave the result below it.

For $p=4$ and $B=1/4$, nearest rounding has two thresholds.

| Quantity whose tininess is tested | Step near $B$ | First magnitude rounded to $B$ |
| --- | --- | --- |
| Denormal-rounded result | $1/32$ | $15/64$ |
| Unrestricted precision-four result | $1/64$ | $31/128$ |

At $15/64$, the denormal result reaches the boundary and the
after-rounding flag is still tiny. At $31/128$, the after-rounding
test becomes false. These cut points come from §6.7, Lemma 6.108.
`tinyBelowGridBoundary_correct` verifies the comparator against
`roundGrid` under its even-boundary hypothesis.
`afterTinyFromMagnitude_correct` covers all inputs below the
smallest normal, including values too far below it to reach it
with a single rounding increment.
-/

namespace FormalArithmetic.Float

/-- **Source:** Russinoff, Chapter 6, §6.7, Lemma 6.108.
**Definition:** Test whether rounding stays below an even boundary, given that
the scaled input magnitude is already below it.
**Rationale:** The applicable comparison is with either the previous grid
point or its midpoint with the boundary.
**Formalization:** The input is expressed in grid units. For odd rounding an
even boundary cannot be reached from below. -/
def tinyBelowGridBoundary (mode : RoundingMode) (negative : Bool) (boundary : Int) (scaled : Rat) : Bool :=
  let previous : Rat := ((boundary - 1 : Int) : Rat)
  match mode with
  | .towardZero | .toOdd => true
  | .awayFromZero => decide (scaled ≤ previous)
  | .towardPositive => if negative then true else decide (scaled ≤ previous)
  | .towardNegative => if negative then decide (scaled ≤ previous) else true
  | .nearestEven | .nearestAway => decide (scaled < previous + 1 / 2)

private def roundedIndex (mode : RoundingMode) (negative : Bool) (scaled : Rat) : Int :=
  let tail := guardSticky (scaled - (scaled.floor : Rat))
  scaled.floor + (roundIncrement mode negative (decide (scaled.floor % 2 = 1)) tail.1 tail.2).toNat

private theorem tail_inexact (x : Rat) :
    ((guardSticky x).1 || (guardSticky x).2) = decide (x ≠ 0) :=
  roundIncrement_exact .awayFromZero false false x

private theorem roundedIndex_tiny (mode : RoundingMode) (negative : Bool) (boundary : Int)
    (scaled : Rat) (below : scaled < (boundary : Rat)) (even : boundary % 2 = 0) :
    decide (roundedIndex mode negative scaled < boundary) =
      tinyBelowGridBoundary mode negative boundary scaled := by
  let previous : Rat := ((boundary - 1 : Int) : Rat)
  have qlt := Rat.floor_lt_iff.mpr below
  have halfPos : 0 < (1 / 2 : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr (by decide))
  by_cases near : scaled.floor = boundary - 1
  · have hodd : (boundary - 1) % 2 = 1 := by omega
    have hprev : previous ≤ scaled := by
      simpa only [near] using Rat.floor_le scaled
    have tzero : scaled - previous = 0 ↔ scaled ≤ previous := by
      have hn : 0 ≤ scaled - previous := (Rat.le_iff_sub_nonneg _ _).mp hprev
      constructor
      · intro h
        conv => lhs; rw [← Rat.sub_add_cancel (a := scaled) (b := previous), h, Rat.zero_add]
        exact Rat.le_refl
      · intro h
        apply Rat.le_antisymm _ hn
        apply Rat.sub_right_le_iff_le_add.mpr
        simpa [Rat.zero_add] using h
    have tmid : ¬ (1 / 2 : Rat) ≤ scaled - previous ↔ scaled < previous + 1 / 2 := by
      rw [Rat.not_le, Rat.sub_lt_iff, Rat.add_comm]
    have hincr (inc : Bool) :
        decide (boundary - 1 + (inc.toNat : Int) < boundary) = !inc := by
      cases inc
      · exact decide_eq_true (by simp; omega)
      · exact decide_eq_false (by simp)
    change decide (roundedIndex mode negative scaled < boundary) =
      tinyBelowGridBoundary mode negative boundary scaled
    simp only [roundedIndex, near, hodd, decide_true, hincr, tinyBelowGridBoundary]
    dsimp only [previous] at tzero tmid
    cases mode <;> cases negative <;> simp only [roundIncrement, Bool.not_false, Bool.not_true,
      Bool.or_true, Bool.and_true, Bool.and_false, tail_inexact,
      ne_eq, tzero, ite_true, Bool.false_eq_true, ite_false]
    all_goals simp only [guardSticky, ← decide_not, tmid, Decidable.not_not]
  · have hq : scaled.floor + 1 ≤ boundary - 1 := by omega
    have hprev : scaled < previous := by
      apply Std.lt_of_lt_of_le (Rat.lt_floor_add_one _)
      exact Rat.intCast_le_intCast.mpr hq
    have hhalf : scaled < previous + 1 / 2 := by
      have hp : previous < previous + 1 / 2 := by
        simpa [Rat.add_zero] using (Rat.add_lt_add_left (c := previous)).mpr halfPos
      exact Std.lt_trans hprev hp
    have hindex : roundedIndex mode negative scaled < boundary := by
      dsimp only [roundedIndex]
      have hbit (bit : Bool) : (bit.toNat : Int) ≤ 1 := by cases bit <;> decide
      have key := hbit (roundIncrement mode negative (decide (scaled.floor % 2 = 1))
        (guardSticky (scaled - (scaled.floor : Rat))).1 (guardSticky (scaled - (scaled.floor : Rat))).2)
      omega
    dsimp only [previous] at hprev hhalf
    cases mode <;> cases negative <;>
      simp only [tinyBelowGridBoundary, hindex, decide_true, Rat.le_of_lt hprev, hhalf,
        Bool.false_eq_true, ite_false, ite_true]

private theorem roundedIndex_nonneg (mode : RoundingMode) (negative : Bool) (scaled : Rat)
    (nonnegative : 0 ≤ scaled) :
    0 ≤ roundedIndex mode negative scaled := by
  have hf : 0 ≤ scaled.floor := Rat.le_floor_iff.mpr nonnegative
  dsimp only [roundedIndex]
  omega

private theorem rounded_grid_magnitude (mode : RoundingMode) (step input : Rat)
    (positive : 0 < step) :
    (roundGrid mode step input).value.abs =
      (roundedIndex mode (decide (input < 0)) (input.abs / step) : Rat) * step := by
  let negative := decide (input < 0)
  let scaled := input.abs / step
  have hscale : 0 ≤ scaled := by
    change 0 ≤ input.abs / step
    rw [Rat.div_def]
    exact Rat.mul_nonneg Rat.abs_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr positive))
  have hinput : (if negative then -input else input) = input.abs := by
    by_cases hs : input < 0
    · simp [negative, hs, Rat.abs_of_nonpos (Rat.le_of_lt hs)]
    · simp [negative, hs, Rat.abs_of_nonneg (Rat.not_lt.mp hs)]
  have hvalue : (roundGrid mode step input).value =
      if negative then -((roundedIndex mode negative scaled : Rat) * step)
      else (roundedIndex mode negative scaled : Rat) * step := by
    dsimp only [roundGrid]
    have himp : (if decide (input < 0) then -input else input) = input.abs := hinput
    rw [himp]
    rfl
  rw [hvalue]
  change (if negative then -((roundedIndex mode negative scaled : Rat) * step)
    else (roundedIndex mode negative scaled : Rat) * step).abs = _
  change _ = (roundedIndex mode negative scaled : Rat) * step
  have hm : 0 ≤ (roundedIndex mode negative scaled : Rat) * step :=
    Rat.mul_nonneg (Rat.intCast_nonneg.mpr (roundedIndex_nonneg mode negative scaled hscale))
      (Rat.le_of_lt positive)
  cases hn : negative <;> simp only [hn] at hm ⊢
  · simpa only [Bool.false_eq_true, ite_false] using Rat.abs_of_nonneg hm
  · simpa only [ite_true, Rat.abs_neg] using Rat.abs_of_nonneg hm

/-- **Source:** Russinoff, Chapter 6, §6.7, Lemma 6.108.
**Statement:** The threshold test agrees with rounding and comparing the rounded
magnitude to the boundary.
**Proof:** Outside the final grid interval a single increment cannot cross the
boundary. Inside it, the retained index is odd and the midpoint is decoded by
the guard bit. Directed modes use exactness and sign.
**Formalization:** The boundary in grid units is an even integer. The theorem
applies to both the normal and denormal grid steps. -/
theorem tinyBelowGridBoundary_correct (mode : RoundingMode) (step input : Rat)
    (boundary : Int) (positive : 0 < step) (even : boundary % 2 = 0)
    (below : input.abs / step < (boundary : Rat)) :
    decide ((roundGrid mode step input).value.abs < (boundary : Rat) * step) =
      tinyBelowGridBoundary mode (decide (input < 0)) boundary (input.abs / step) := by
  rw [rounded_grid_magnitude mode step input positive]
  simp only [Rat.mul_lt_mul_right positive, Rat.intCast_lt_intCast]
  exact roundedIndex_tiny mode (decide (input < 0)) boundary (input.abs / step) below even

private theorem scale_boundary (minNormalExponent : Int) (shift : Nat) :
    (((2 ^ shift : Nat) : Int) : Rat) * binaryScale (minNormalExponent - (shift : Int)) =
      binaryScale minNormalExponent := by
  rw [show (((2 ^ shift : Nat) : Int) : Rat) = binaryScale (shift : Int) by
    simp [binaryScale, Rat.zpow_natCast]]
  rw [← binaryScale_add]
  congr 1
  omega

private theorem threshold_power (mode : RoundingMode) (input : Rat) (minNormalExponent : Int)
    (shift : Nat) (positiveShift : 0 < shift) (below : input.abs < binaryScale minNormalExponent) :
    let step := binaryScale (minNormalExponent - (shift : Int))
    decide ((roundGrid mode step input).value.abs < binaryScale minNormalExponent) =
      tinyBelowGridBoundary mode (decide (input < 0)) ((2 ^ shift : Nat) : Int) (input.abs / step) := by
  let step := binaryScale (minNormalExponent - (shift : Int))
  have hstep : 0 < step := binaryScale_pos _
  have hscale := scale_boundary minNormalExponent shift
  have hratio : input.abs / step < (((2 ^ shift : Nat) : Int) : Rat) :=
    (Rat.div_lt_iff hstep).mpr (hscale.symm ▸ below)
  have heven : ((↑(2 ^ shift : Nat) : Int) % 2) = 0 := by
    cases shift with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ]
      have hm : (2 ^ k * 2 : Nat) % 2 = 0 := by simp
      exact congrArg (fun n : Nat => (n : Int)) hm
  have h := tinyBelowGridBoundary_correct mode step input _ hstep heven hratio
  rwa [hscale] at h

/-- **Source:** Russinoff, Chapter 6, §6.7, Lemma 6.108.
**Statement:** For a value below the smallest normal, the boundary threshold
predicts whether the denormal-rounded value stays below it.
**Proof:** The smallest normal has even index on the denormal grid, so the general
threshold result applies.
**Formalization:** The number of grid steps is $2^{p-1}$ and precision is at least two. -/
theorem denormalTiny_threshold (mode : RoundingMode) (input : Rat) (minNormalExponent : Int)
    (precision : Nat) (valid : 2 ≤ precision) (below : input.abs < binaryScale minNormalExponent) :
    let step := binaryScale (minNormalExponent + 1 - (precision : Int))
    decide ((roundDenormal mode precision minNormalExponent input).value.abs <
      binaryScale minNormalExponent) =
      tinyBelowGridBoundary mode (decide (input < 0)) ((2 ^ (precision - 1) : Nat) : Int)
        (input.abs / step) := by
  unfold roundDenormal
  have he : minNormalExponent + 1 - (precision : Int) =
      minNormalExponent - ((precision - 1 : Nat) : Int) := by omega
  dsimp only
  rw [he]
  exact threshold_power mode input minNormalExponent (precision - 1) (by omega) below

/-- **Source:** Russinoff, Chapter 6, §6.7, Lemma 6.108.
**Statement:** For inputs in the binade immediately below the smallest normal,
the boundary threshold predicts the after-rounding tininess flag.
**Proof:** The input is in exponent $E-1$, so its precision grid has $2^p$ steps
to the normal boundary. Apply the even-boundary result at that step.
**Formalization:** The theorem accepts either sign and precision at least one. -/
theorem afterRoundingTiny_threshold (mode : RoundingMode) (input : Rat) (minNormalExponent : Int)
    (precision : Nat) (valid : 0 < precision)
    (near : binaryScale (minNormalExponent - 1) ≤ input.abs)
    (below : input.abs < binaryScale minNormalExponent) :
    isTiny .afterRounding mode precision minNormalExponent input =
      tinyBelowGridBoundary mode (decide (input < 0)) ((2 ^ precision : Nat) : Int)
        (input.abs / binaryScale (minNormalExponent - (precision : Int))) := by
  have hm : 0 < input.abs := Std.lt_of_lt_of_le (binaryScale_pos _) near
  have hupper : input.abs < binaryScale (minNormalExponent - 1 + 1) := by
    rwa [show minNormalExponent - 1 + 1 = minNormalExponent by omega]
  have hx : input ≠ 0 := Rat.abs_pos_iff.mp hm
  have ha : input.abs ≠ 0 := Rat.ne_of_gt hm
  have hSame : binaryExponent input = binaryExponent input.abs := by
    simp only [binaryExponent, hx, ha, ite_false, Rat.abs_of_nonneg Rat.abs_nonneg]
  have e := hSame.trans (exponent_of_interval hm near hupper)
  simp only [isTiny, roundPrecision, e]
  rw [show minNormalExponent - 1 + 1 - (precision : Int) =
    minNormalExponent - (precision : Int) by omega]
  exact threshold_power mode input minNormalExponent precision valid below

private theorem scale_monotone (a b : Int) (h : a ≤ b) : binaryScale a ≤ binaryScale b := by
  have he : b = a + ((b - a).toNat : Int) := by omega
  conv => rhs; rw [he, binaryScale_add]
  have hc : 1 ≤ binaryScale ((b - a).toNat : Int) := by
    rw [show binaryScale ((b - a).toNat : Int) = ((2 ^ (b - a).toNat : Nat) : Rat) by
      rw [binaryScale, Rat.zpow_natCast, Rat.natCast_pow]; rfl]
    exact (Rat.natCast_le_natCast (a := 1)).mpr (Nat.two_pow_pos _)
  simpa using Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt (binaryScale_pos a))

private theorem roundedIndex_le (mode : RoundingMode) (negative : Bool) (scaled : Rat)
    (bound : Int) (below : scaled < (bound : Rat)) :
    roundedIndex mode negative scaled ≤ bound := by
  have hq := Rat.floor_lt_iff.mpr below
  dsimp only [roundedIndex]
  have hbit (bit : Bool) : (bit.toNat : Int) ≤ 1 := by cases bit <;> decide
  have key := hbit (roundIncrement mode negative (decide (scaled.floor % 2 = 1))
    (guardSticky (scaled - (scaled.floor : Rat))).1 (guardSticky (scaled - (scaled.floor : Rat))).2)
  omega

/-- **Source:** Russinoff, Chapter 6, §6.7, Lemma 6.108.
**Statement:** An input below half the smallest normal remains tiny after
unrestricted-exponent precision rounding.
**Proof:** Its next binade starts no higher than half the smallest normal.
A single increment cannot exceed that binade endpoint.
**Formalization:** The zero input is exact. The nonzero result is bounded on the
grid at the input's binary exponent. -/
theorem afterRoundingTiny_below (mode : RoundingMode) (input : Rat) (minNormalExponent : Int)
    (precision : Nat) (far : input.abs < binaryScale (minNormalExponent - 1)) :
    isTiny .afterRounding mode precision minNormalExponent input = true := by
  by_cases hx : input = 0
  · subst input
    have exactZero := roundPrecision_onGrid mode precision 0 0
      (by simp [Rat.zero_mul])
    simp [isTiny, exactZero, Rat.abs_zero, binaryScale_pos]
  let e := binaryExponent input
  have bounds := binaryExponent_bounds input hx
  have exp_lt : e < minNormalExponent - 1 := by
    by_cases h : e < minNormalExponent - 1
    · exact h
    · have le := scale_monotone (minNormalExponent - 1) e (by omega)
      exact False.elim ((Rat.not_lt.mpr (Rat.le_trans le bounds.1)) far)
  let step := binaryScale (e + 1 - (precision : Int))
  have hp : 0 < step := binaryScale_pos _
  have hbound := scale_boundary (e + 1) precision
  have hratio : input.abs / step < (((2 ^ precision : Nat) : Int) : Rat) :=
    (Rat.div_lt_iff hp).mpr (hbound.symm ▸ bounds.2)
  have hu :
      (roundGrid mode step input).value.abs ≤ binaryScale (e + 1) := by
    rw [rounded_grid_magnitude mode step input hp, ← hbound]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr
      (roundedIndex_le mode _ _ _ hratio)) (Rat.le_of_lt hp)
  have hfar := Rat.le_trans hu (scale_monotone (e + 1) (minNormalExponent - 1) (by omega))
  have hhalf : binaryScale (minNormalExponent - 1) < binaryScale minNormalExponent := by
    have he : minNormalExponent = (minNormalExponent - 1) + 1 := by omega
    conv => rhs; rw [he, binaryScale_add]
    have htwo : (1 : Rat) < binaryScale 1 := by
      rw [show binaryScale 1 = 2 by rfl]
      decide
    simpa using Rat.mul_lt_mul_of_pos_left htwo (binaryScale_pos _)
  exact decide_eq_true (Std.lt_of_le_of_lt hfar hhalf)

/-- **Source:** Russinoff, Chapter 6, §6.7, Lemma 6.108.
**Definition:** Test after-rounding tininess by comparing magnitudes with fixed
boundary thresholds.
**Rationale:** Only the binade immediately below the smallest normal can round
up into it.
**Formalization:** This implementation is for inputs already below the smallest
normal. It does not calculate the input exponent. -/
def afterTinyFromMagnitude (mode : RoundingMode) (precision : Nat)
    (minNormalExponent : Int) (input : Rat) : Bool :=
  if input.abs < binaryScale (minNormalExponent - 1) then true
  else
    tinyBelowGridBoundary mode (decide (input < 0)) ((2 ^ precision : Nat) : Int)
      (input.abs / binaryScale (minNormalExponent - (precision : Int)))

/-- **Source:** Russinoff, Chapter 6, §6.7, Lemma 6.108.
**Statement:** The threshold-only algorithm equals unrestricted-precision
after-rounding tininess for all magnitudes below the smallest normal.
**Proof:** Use the bound below half the smallest normal and the sharp threshold
in the immediately preceding binade.
**Formalization:** The executable path requires neither normal rounding nor
binary normalization. -/
theorem afterTinyFromMagnitude_correct (mode : RoundingMode) (precision : Nat)
    (minNormalExponent : Int) (input : Rat) (valid : 0 < precision)
    (below : input.abs < binaryScale minNormalExponent) :
    afterTinyFromMagnitude mode precision minNormalExponent input =
      isTiny .afterRounding mode precision minNormalExponent input := by
  unfold afterTinyFromMagnitude
  split
  · rename_i far
    exact (afterRoundingTiny_below mode input minNormalExponent precision far).symm
  · rename_i near
    exact (afterRoundingTiny_threshold mode input minNormalExponent precision valid
      (Rat.not_lt.mp near) below).symm

/-- **Source:** Russinoff, Chapter 6, §6.7, Lemma 6.108.
**Statement:** The fixed grid immediately below the smallest normal gives the
after-rounding tininess threshold for every input below the normal boundary.
**Proof:** Near the boundary use its exact binade step. Farther below, both
tests are true because the midpoint and the grid predecessor are above the input.
**Formalization:** This form supports comparison-only implementations that
never calculate a binade. -/
theorem afterRoundingTiny_threshold_all (mode : RoundingMode) (input : Rat)
    (minNormalExponent : Int) (precision : Nat) (valid : 0 < precision)
    (below : input.abs < binaryScale minNormalExponent) :
    isTiny .afterRounding mode precision minNormalExponent input =
      tinyBelowGridBoundary mode (decide (input < 0)) ((2 ^ precision : Nat) : Int)
        (input.abs / binaryScale (minNormalExponent - (precision : Int))) := by
  by_cases near : binaryScale (minNormalExponent - 1) ≤ input.abs
  · exact afterRoundingTiny_threshold mode input minNormalExponent precision valid near below
  · rw [afterRoundingTiny_below mode input minNormalExponent precision (Rat.not_le.mp near)]
    let step := binaryScale (minNormalExponent - (precision : Int))
    have hp : 0 < step := binaryScale_pos _
    let midpoint : Int := ↑(2 ^ (precision - 1) : Nat)
    have hs : (midpoint : Rat) * step = binaryScale (minNormalExponent - 1) := by
      have he : minNormalExponent - (precision : Int) = minNormalExponent - 1 - ((precision - 1 : Nat) : Int) := by omega
      dsimp only [midpoint, step]
      rw [he]
      exact scale_boundary _ _
    have hx : input.abs / step < (midpoint : Rat) :=
      (Rat.div_lt_iff hp).mpr (hs.symm ▸ Rat.not_le.mp near)
    have hm : midpoint ≤ (↑(2 ^ precision : Nat) : Int) - 1 := by
      cases precision with
      | zero => omega
      | succ p =>
        change (↑(2 ^ p : Nat) : Int) ≤ ↑(2 ^ (p + 1) : Nat) - 1
        have hh : 0 < 2 ^ p := Nat.two_pow_pos p
        have hp : (2 ^ (p + 1) : Nat) = 2 ^ p * 2 := Nat.pow_succ _ _
        rw [hp, Int.natCast_mul]
        omega
    have hp' : input.abs / step < (((↑(2 ^ precision : Nat) : Int) - 1 : Int) : Rat) :=
      Std.lt_of_lt_of_le hx (Rat.intCast_le_intCast.mpr hm)
    have hhalf : 0 < (1 / 2 : Rat) := by
      rw [Rat.div_def]
      exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr (by decide))
    have hm' : input.abs / step < (((↑(2 ^ precision : Nat) : Int) - 1 : Int) : Rat) + 1 / 2 := by
      apply Std.lt_trans hp'
      simpa only [Rat.add_zero] using (Rat.add_lt_add_left (c := (((↑(2 ^ precision : Nat) : Int) - 1 : Int) : Rat))).mpr hhalf
    dsimp only [step] at hp' hm'
    cases mode <;> by_cases sign : input < 0 <;> simp only [tinyBelowGridBoundary, sign,
      decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, Rat.le_of_lt hp', hm']

/-- **Source:** Russinoff, Chapter 6, §6.7, Lemma 6.110.
**Statement:** A normal-range input stays at or above the smallest normal after
unrestricted-exponent precision rounding.
**Proof:** The lower end of the input binade is on the target grid. Rounding
never goes below that end.
**Formalization:** Normal range means the magnitude is at least the format's
smallest normal. This bound needs no upper exponent cutoff. -/
theorem afterRoundingTiny_of_normal (mode : RoundingMode) (input : Rat) (minNormalExponent : Int)
    (precision : Nat) (valid : 0 < precision)
    (normal : binaryScale minNormalExponent ≤ input.abs) :
    isTiny .afterRounding mode precision minNormalExponent input = false := by
  let e := binaryExponent input
  have hp : 0 < input.abs := Std.lt_of_lt_of_le (binaryScale_pos _) normal
  obtain ⟨lower, upper⟩ := binaryExponent_bounds input (Rat.abs_pos_iff.mp hp)
  have hle : minNormalExponent ≤ e := by
    by_cases h : minNormalExponent ≤ e
    · exact h
    · have hl := scale_monotone (e + 1) minNormalExponent (by omega)
      exact False.elim ((Rat.not_lt.mpr (Rat.le_trans hl normal)) upper)
  let step := binaryScale (e + 1 - (precision : Int))
  have hstep : 0 < step := binaryScale_pos _
  let first : Int := ↑(2 ^ (precision - 1) : Nat)
  have hfirst : (first : Rat) * step = binaryScale e := by
    have he : e + 1 - (precision : Int) = e - ((precision - 1 : Nat) : Int) := by omega
    dsimp only [first, step]
    rw [he]
    exact scale_boundary _ _
  let scaled := input.abs / step
  have ha : (first : Rat) ≤ scaled := by
    apply Rat.le_of_mul_le_mul_right (c := step) _ hstep
    rw [hfirst, Rat.div_mul_cancel (Rat.ne_of_gt hstep)]
    exact lower
  have hf : first ≤ scaled.floor := Rat.le_floor_iff.mpr ha
  have index_bound :
      first ≤ roundedIndex mode (decide (input < 0)) scaled := by
    dsimp only [roundedIndex]
    omega
  have result_bound :
      binaryScale minNormalExponent ≤ (roundGrid mode step input).value.abs := by
    apply Rat.le_trans (scale_monotone minNormalExponent e hle)
    rw [← hfirst, rounded_grid_magnitude mode step input hstep]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr index_bound) (Rat.le_of_lt hstep)
  exact decide_eq_false (Rat.not_lt.mpr result_bound)

end FormalArithmetic.Float
