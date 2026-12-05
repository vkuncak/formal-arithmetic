import FormalArithmetic.Float.PrecisionRounding

/-!
# Odd rounding between nested rational grids

Imagine drawing the coarse rounder's endpoints and midpoints on the
fine grid. A first rounding is safe if the final rounder can still
tell which side of each mark the input occupied, including equality.
Odd rounding keeps any exact point. Between two fine grid points it
chooses the odd endpoint. This choice preserves both
strict comparison and equality with every even fine grid point. A
coarse grid spaced at four or more power-of-two multiples of the fine
step has both its grid points and its midpoints at even fine indices.
Those comparisons determine the final rounded value.

## Why midpoint information survives

Take fine steps of $1/8$ and coarse steps of $1/2$. Near the coarse
midpoint $5/4$ the fine grid has indices 9, 10 and 11. The point
$39/32$ lies between 9 and 10 fine steps, so odd rounding chooses
$9/8$. The point $41/32$ lies between 10 and 11 and chooses $11/8$.
An input exactly at $5/4$ stays there. The three cases preserve
the comparisons to index 10, which is even. A later nearest-even
rounder still distinguishes a true tie from either side of it.

`roundGrid_odd_preserves_even` gives this property for any positive
fine spacing. `roundGrid_odd_intermediate` uses it at coarse
endpoints and midpoints, following Lemma 6.92. When the coarse
spacing is $4m$ fine steps for a positive integer $m$, coarse
endpoints have indices divisible by $4m$ and the midpoint offset
is $2m$. Both indices are even. The argument uses exact order and
equality, including for rationals with infinite binary expansions.
-/

namespace FormalArithmetic.Float

private def roundIndex (mode : RoundingMode) (negative : Bool) (scaled : Rat) : Int :=
  let q := scaled.floor
  let bits := guardSticky (scaled - (q : Rat))
  q + (roundIncrement mode negative (decide (q % 2 = 1)) bits.1 bits.2).toNat

private theorem compare_sub_eq (x y z : Rat) : x - y = z ↔ x = z + y := by
  constructor
  · intro h
    simpa only [Rat.sub_add_cancel] using congrArg (· + y) h
  · intro h
    rw [h, Rat.add_sub_cancel]

private theorem oddIndex_rule (negative : Bool) (scaled : Rat) :
    roundIndex .toOdd negative scaled =
      scaled.floor + if scaled = (scaled.floor : Rat) ∨ scaled.floor % 2 = 1 then 0 else 1 := by
  dsimp only [roundIndex]
  rw [roundIncrement_exact]
  simp only [ne_eq, compare_sub_eq, Rat.zero_add]
  by_cases exact : scaled = (scaled.floor : Rat)
  · rw [ite_eq_left (Or.inl exact), decide_eq_false (not_not_intro exact)]
    rfl
  · by_cases odd : scaled.floor % 2 = 1
    · rw [ite_eq_left (Or.inr odd), decide_eq_true odd]
      simp
    · rw [ite_eq_right (fun h => h.elim exact odd), decide_eq_true exact, decide_eq_false odd]
      rfl

private theorem oddIndex_order (negative : Bool) (scaled : Rat) (edge : Int)
    (even : edge % 2 = 0) :
    (scaled < (edge : Rat) ↔ roundIndex .toOdd negative scaled < edge) ∧
    (scaled = (edge : Rat) ↔ roundIndex .toOdd negative scaled = edge) := by
  rw [← Rat.floor_lt_iff, oddIndex_rule]
  by_cases exact : scaled = (scaled.floor : Rat)
  · rw [ite_eq_left (Or.inl exact), Int.add_zero]
    refine ⟨Iff.rfl, ?_⟩
    constructor
    · intro h
      rw [h, Rat.floor_intCast]
    · intro h
      rw [← h]
      exact exact
  · have hn : scaled ≠ (edge : Rat) := by
      intro h
      have f : scaled.floor = edge := by rw [h, Rat.floor_intCast]
      exact exact (by rw [f, h])
    simp only [exact, false_or, hn, false_iff]
    by_cases odd : scaled.floor % 2 = 1
    · rw [ite_eq_left odd, Int.add_zero]
      exact ⟨Iff.rfl, by omega⟩
    · rw [ite_eq_right odd]
      exact ⟨by omega, by omega⟩

private theorem oddIndex_positive (negative : Bool) (scaled : Rat) (positive : 0 < scaled) :
    0 < roundIndex .toOdd negative scaled := by
  have hn : 0 ≤ scaled.floor := Rat.le_floor_iff.mpr (Rat.le_of_lt positive)
  rw [oddIndex_rule]
  split
  · rename_i h
    rcases h with exact | odd
    · have hp : 0 < (scaled.floor : Rat) := exact ▸ positive
      exact by simpa using (Rat.intCast_pos.mp hp)
    · omega
  · omega

private theorem ratio_nonneg (step value : Rat) (positive : 0 < step) (hn : 0 ≤ value) :
    0 ≤ value / step := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg hn (Rat.le_of_lt (Rat.inv_pos.mpr positive))

private theorem roundIndex_nonneg (mode : RoundingMode) (negative : Bool) (scaled : Rat)
    (nonnegative : 0 ≤ scaled) : 0 ≤ roundIndex mode negative scaled := by
  have hn : 0 ≤ scaled.floor := Rat.le_floor_iff.mpr nonnegative
  dsimp only [roundIndex]
  omega

private theorem roundGrid_value (mode : RoundingMode) (step input : Rat) :
    let negative := decide (input < 0)
    let magnitude := (roundIndex mode negative (input.abs / step) : Rat) * step
    (roundGrid mode step input).value = if negative then -magnitude else magnitude := by
  have h : (if decide (input < 0) then -input else input) = input.abs := by
    by_cases hs : input < 0
    · simp [hs, Rat.abs_of_nonpos (Rat.le_of_lt hs)]
    · simp [hs, Rat.abs_of_nonneg (Rat.not_lt.mp hs)]
  dsimp only [roundGrid]
  rw [h]
  rfl

private theorem abs_roundGrid_value (mode : RoundingMode) (step input : Rat) (hp : 0 < step) :
    (roundGrid mode step input).value.abs =
      (roundIndex mode (decide (input < 0)) (input.abs / step) : Rat) * step := by
  rw [roundGrid_value]
  let mag := (roundIndex mode (decide (input < 0)) (input.abs / step) : Rat) * step
  change (if decide (input < 0) then -mag else mag).abs = mag
  have hn : 0 ≤ mag :=
    Rat.mul_nonneg (Rat.intCast_nonneg.mpr (roundIndex_nonneg _ _ _ (ratio_nonneg _ _ hp Rat.abs_nonneg)))
      (Rat.le_of_lt hp)
  by_cases sign : input < 0 <;> simp [sign, Rat.abs_neg, Rat.abs_of_nonneg hn]

private theorem oddGrid_sign (step input : Rat) (hp : 0 < step) :
    decide ((roundGrid .toOdd step input).value < 0) = decide (input < 0) := by
  rw [roundGrid_value]
  by_cases sign : input < 0
  · have ha : 0 < input.abs := by
      apply Rat.abs_pos_iff.mpr
      exact Rat.ne_of_lt sign
    have hq : 0 < input.abs / step := (Rat.lt_div_iff hp).mpr (by simpa [Rat.zero_mul] using ha)
    have hm : 0 < (roundIndex .toOdd true (input.abs / step) : Rat) * step :=
      Rat.mul_pos (Rat.intCast_pos.mpr (oddIndex_positive true _ hq)) hp
    have hneg : -((roundIndex .toOdd true (input.abs / step) : Rat) * step) < 0 :=
      Rat.neg_lt_iff.mpr (by simpa [Rat.neg_zero] using hm)
    simp [sign, hneg]
  · have hm : 0 ≤ (roundIndex .toOdd false (input.abs / step) : Rat) * step :=
      Rat.mul_nonneg (Rat.intCast_nonneg.mpr
        (roundIndex_nonneg .toOdd false _ (ratio_nonneg _ _ hp Rat.abs_nonneg))) (Rat.le_of_lt hp)
    simp [sign, Rat.not_lt.mpr hm]

/-- **Source:** Russinoff, Chapter 6, §6.4 and Lemma 6.92.
**Statement:** Odd rounding preserves both strict comparison and equality of
the input magnitude to every even grid point.
**Proof:** An exact integer index is fixed. An inexact index becomes odd and
cannot cross an even index.
**Formalization:** The even index is represented as twice an integer. -/
theorem roundGrid_odd_preserves_even (step input : Rat) (hp : 0 < step) (index : Int) :
    let edge := ((2 * index : Int) : Rat) * step
    let jammed := (roundGrid .toOdd step input).value
    (input.abs < edge ↔ jammed.abs < edge) ∧ (input.abs = edge ↔ jammed.abs = edge) := by
  dsimp only
  rw [abs_roundGrid_value _ _ _ hp]
  have hneg := Rat.ne_of_gt hp
  obtain ⟨hlo, heq⟩ := oddIndex_order (decide (input < 0)) (input.abs / step)
    (2 * index) (by omega)
  constructor
  · rw [Rat.mul_lt_mul_right hp, Rat.intCast_lt_intCast]
    exact (Rat.div_lt_iff hp).symm.trans hlo
  · have cancel (x y : Rat) : x * step = y * step ↔ x = y := by
      constructor
      · intro h
        simpa only [Rat.mul_div_cancel hneg] using congrArg (· / step) h
      · rintro rfl
        rfl
    conv => lhs; lhs; rw [← Rat.div_mul_cancel (a := input.abs) hneg]
    rw [cancel, cancel, Rat.intCast_inj]
    exact heq

private theorem grid_edge (fine : Rat) (factor index : Int) :
    (index : Rat) * ((4 : Rat) * (factor : Rat) * fine) =
      ((2 * (2 * factor * index) : Int) : Rat) * fine := by
  push_cast
  rw [← Rat.mul_assoc (index : Rat) _ fine, ← Rat.mul_assoc (2 : Rat) _ (index : Rat),
    ← Rat.mul_assoc (2 : Rat) (2 : Rat) _]
  rw [show (2 : Rat) * 2 = 4 from (Rat.intCast_mul 2 2).symm, Rat.mul_comm (index : Rat)]

private theorem half_edge (fine : Rat) (factor : Int) :
    (1 / 2 : Rat) * ((4 : Rat) * (factor : Rat) * fine) = ((2 * factor : Int) : Rat) * fine := by
  push_cast
  rw [← Rat.mul_assoc (1 / 2 : Rat) _ fine, ← Rat.mul_assoc (1 / 2 : Rat) (4 : Rat)]
  have htwo : (1 / 2 : Rat) * 4 = 2 := by
    rw [← show (2 : Rat) * 2 = 4 from (Rat.intCast_mul 2 2).symm, ← Rat.mul_assoc,
      Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0), Rat.one_mul]
  rw [htwo]

private theorem midpoint_edge (fine : Rat) (factor index : Int) :
    ((index : Rat) + 1 / 2) * ((4 : Rat) * (factor : Rat) * fine) =
      ((2 * (2 * factor * index + factor) : Int) : Rat) * fine := by
  rw [Rat.add_mul, grid_edge, half_edge, ← Rat.add_mul, ← Rat.intCast_add, Int.mul_add]

private theorem ratio_eq_iff {value edge step : Rat} (nonzero : step ≠ 0) :
    value / step = edge ↔ value = edge * step := by
  constructor
  · intro h
    simpa only [Rat.div_mul_cancel nonzero] using congrArg (· * step) h
  · intro h
    rw [h, Rat.mul_div_cancel nonzero]

private theorem same_floor (x y : Rat) (order : ∀ bound : Int, x < (bound : Rat) ↔ y < (bound : Rat)) :
    x.floor = y.floor := by
  apply Int.le_antisymm
  · have h := Rat.floor_lt_iff.mpr ((order (y.floor + 1)).mpr (Rat.lt_floor_add_one y))
    omega
  · have h := Rat.floor_lt_iff.mpr ((order (x.floor + 1)).mp (Rat.lt_floor_add_one x))
    omega

private theorem same_discarded (x y : Rat) (index : Int)
    (sameInteger : x = (index : Rat) ↔ y = (index : Rat))
    (sameMidpointOrder : x < (index : Rat) + 1 / 2 ↔ y < (index : Rat) + 1 / 2)
    (sameMidpoint : x = (index : Rat) + 1 / 2 ↔ y = (index : Rat) + 1 / 2) :
    guardSticky (x - (index : Rat)) = guardSticky (y - (index : Rat)) := by
  have hg : (1 / 2 : Rat) ≤ x - (index : Rat) ↔ (1 / 2 : Rat) ≤ y - (index : Rat) := by
    rw [← Rat.not_lt, ← Rat.not_lt]
    simp only [Rat.sub_lt_iff, Rat.add_comm (1 / 2 : Rat) (index : Rat), sameMidpointOrder]
  unfold guardSticky
  simp only [hg]
  by_cases h : (1 / 2 : Rat) ≤ y - (index : Rat)
  · simp only [h, decide_true, ite_true, ne_eq, compare_sub_eq,
      Rat.add_comm (1 / 2 : Rat) (index : Rat), sameMidpoint]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, ne_eq, compare_sub_eq, Rat.zero_add,
      sameInteger]

private theorem outcomes_equal (a b : Rounded) (value : a.value = b.value) (flag : a.inexact = b.inexact) :
    a = b := by
  cases a
  cases b
  simp_all

/-- **Source:** Russinoff, Chapter 6, Lemma 6.92.
**Statement:** For arbitrary rational inputs, rounding to odd on a fine grid
followed by rounding on a coarser grid agrees with direct rounding there.
**Proof:** Odd rounding preserves the sign and every comparison to an even
fine grid index. The coarser grid and all its midpoints use such indices, so
both paths produce the same floor, guard, sticky, and parity.
**Formalization:** The coarse step is a positive multiple of four times the
fine step. Only exact rational comparisons occur. -/
theorem roundGrid_odd_intermediate (mode : RoundingMode) (fine input : Rat) (factor : Int)
    (finePositive : 0 < fine) (factorPositive : 0 < factor) :
    let coarse := (4 : Rat) * (factor : Rat) * fine
    roundGrid mode coarse (roundGrid .toOdd fine input).value = roundGrid mode coarse input := by
  let coarse := (4 : Rat) * (factor : Rat) * fine
  let jammed := (roundGrid .toOdd fine input).value
  let x := input.abs / coarse
  let y := jammed.abs / coarse
  have hp : 0 < coarse := Rat.mul_pos (Rat.mul_pos (by decide)
    (Rat.intCast_pos.mpr factorPositive)) finePositive
  have hn := Rat.ne_of_gt hp
  have edgeOrder (i : Int) : x < (i : Rat) ↔ y < (i : Rat) := by
    dsimp only [x, y, coarse]
    rw [Rat.div_lt_iff hp, Rat.div_lt_iff hp, grid_edge]
    exact (roundGrid_odd_preserves_even fine input finePositive (2 * factor * i)).1
  have edgeEq (i : Int) : x = (i : Rat) ↔ y = (i : Rat) := by
    dsimp only [x, y, coarse]
    rw [ratio_eq_iff hn, ratio_eq_iff hn, grid_edge]
    exact (roundGrid_odd_preserves_even fine input finePositive (2 * factor * i)).2
  have midpointOrder (i : Int) : x < (i : Rat) + 1 / 2 ↔ y < (i : Rat) + 1 / 2 := by
    dsimp only [x, y, coarse]
    rw [Rat.div_lt_iff hp, Rat.div_lt_iff hp, midpoint_edge]
    exact (roundGrid_odd_preserves_even fine input finePositive (2 * factor * i + factor)).1
  have midpointEq (i : Int) : x = (i : Rat) + 1 / 2 ↔ y = (i : Rat) + 1 / 2 := by
    dsimp only [x, y, coarse]
    rw [ratio_eq_iff hn, ratio_eq_iff hn, midpoint_edge]
    exact (roundGrid_odd_preserves_even fine input finePositive (2 * factor * i + factor)).2
  have hfloor := same_floor x y edgeOrder
  have hbits := same_discarded x y x.floor (edgeEq _) (midpointOrder _) (midpointEq _)
  have hs : decide (jammed < 0) = decide (input < 0) := oddGrid_sign fine input finePositive
  change roundGrid mode coarse jammed = roundGrid mode coarse input
  apply outcomes_equal
  · rw [roundGrid_value, roundGrid_value, hs]
    change (if decide (input < 0) then -((roundIndex mode _ y : Rat) * coarse)
      else (roundIndex mode _ y : Rat) * coarse) = (if decide (input < 0) then
        -((roundIndex mode _ x : Rat) * coarse) else (roundIndex mode _ x : Rat) * coarse)
    have hi : roundIndex mode (decide (input < 0)) x = roundIndex mode (decide (input < 0)) y := by
      dsimp only [roundIndex]
      conv => rhs; rw [← hfloor]
      rw [hbits]
    rw [hi]
  · rw [roundGrid_inexact, roundGrid_inexact]
    have mag (r : Rat) : (if r < 0 then -r else r) = r.abs := by
      by_cases h : r < 0
      · simp [h, Rat.abs_of_nonpos (Rat.le_of_lt h)]
      · simp [h, Rat.abs_of_nonneg (Rat.not_lt.mp h)]
    rw [mag jammed, mag input]
    change decide (y ≠ (y.floor : Rat)) = decide (x ≠ (x.floor : Rat))
    conv => lhs; rw [← hfloor]
    simp only [ne_eq, edgeEq]

end FormalArithmetic.Float
