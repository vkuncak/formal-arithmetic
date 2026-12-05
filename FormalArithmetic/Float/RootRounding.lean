import FormalArithmetic.Float.RootCompare
import FormalArithmetic.Float.PrecisionRounding

/-!
# Rounding a root inside rational bounds

At a fixed grid step, all choices of rounding direction are determined
by comparisons to grid points and midpoints. The odd root preserves
these comparisons when it carries at least two more bits than the final
precision. A lower bound whose square fits cannot cross one of those
cut points upward; an upper bound whose square covers the input cannot
cross one downward.

## What the final rounding stage needs from the root circuit

If the target precision is $p$, nearest rounding compares against
half-steps as well as the grid endpoints needed by directed modes.
Both kinds of boundary can be represented with one extra bit.
An odd-root approximation carrying a further bit preserves
comparisons with them. This explains the two-bit margin in
Lemma 7.17. In `rootApprox_round_bracket`, the parameter `k`
gives internal precision `k+1` and must satisfy $k\ge p+1$.
The result is a bracket in the **rounded** target grid proved
by comparing two squares.

For example, $(11/8)^2<2<(23/16)^2$. At target precision two
both endpoints round to $3/2$ under nearest-even, so the
rounded odd-root reference for 2 also gives $3/2$. If the
rounded endpoints differ, the theorem gives their enclosing
interval. This is a useful reference contract for Chapter 10,
where the digit-recurrence implementations establish their
own squared bounds in `FormalArithmetic.SRT.root4_squared_bounds`
and `FormalArithmetic.SRT.root8_squared`.

```lean
import FormalArithmetic.Float.RootRounding
open FormalArithmetic.Float

#eval (roundPrecision .nearestEven 2 (rootApprox 2 3)).value
```
-/

namespace FormalArithmetic.Float

private def increment (mode : RoundingMode) (i : Int) (tail : Rat) : Bool :=
  roundIncrement mode false (decide (i % 2 = 1)) (guardSticky tail).1 (guardSticky tail).2

private theorem increment_order (mode : RoundingMode) (i : Int) (a b : Rat)
    (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (z : 0 < a → 0 < b) (l : 1/2 ≤ a → 1/2 ≤ b) (s : 1/2 < a → 1/2 < b) :
    (increment mode i a).toNat ≤ (increment mode i b).toNat := by
  simp only [increment, roundIncrement_exact]
  cases mode <;> simp only [Bool.not_false, Bool.and_true, Bool.and_false]
  all_goals grind only [Bool.toNat]

private theorem gridPositive (mode : RoundingMode) {step input : Rat} (h : 0 ≤ input) :
    let x := input/step
    let i := x.floor
    (roundGrid mode step input).value = ((i + (increment mode i (x - (i:Rat))).toNat : Int) : Rat)*step := by
  simp only [roundGrid, Rat.not_lt.mpr h, decide_false, Bool.false_eq_true, ite_false, increment]

private theorem grid_le_cuts (mode : RoundingMode) (step a b : Rat)
    (positive : 0 < step) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cuts : ∀ j : Nat, let c := ((j : Rat)/2)*step
      (c ≤ a → c ≤ b) ∧ (c < a → c < b)) :
    (roundGrid mode step a).value ≤ (roundGrid mode step b).value := by
  let A := a/step
  let B := b/step
  let i := A.floor
  let j := B.floor
  have aEq : A*step = a := Rat.div_mul_cancel (Rat.ne_of_gt positive)
  have bEq : B*step = b := Rat.div_mul_cancel (Rat.ne_of_gt positive)
  have transfer (k : Nat) : let c := (k : Rat)/2
      (c ≤ A → c ≤ B) ∧ (c < A → c < B) := by
    dsimp only
    obtain ⟨le, lt⟩ := cuts k
    constructor
    · intro h
      apply Rat.le_of_mul_le_mul_right (c := step) _ positive
      rw [bEq]
      apply le
      rw [← aEq]
      exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt positive)
    · intro h
      apply (Rat.mul_lt_mul_right positive).mp
      rw [bEq]
      apply lt
      rw [← aEq]
      exact (Rat.mul_lt_mul_right positive).mpr h
  have Apos : 0 ≤ A := by
    apply Rat.le_of_mul_le_mul_right (c := step) _ positive
    simpa only [Rat.zero_mul, aEq] using ha
  have iPos : 0 ≤ i := Rat.le_floor_iff.mpr Apos
  have iw : (i.toNat : Rat) = (i:Rat) := by
    rw [← Rat.intCast_natCast, Int.toNat_of_nonneg iPos]
  have ct := transfer (2*i.toNat)
  have ck : ((2*i.toNat : Nat) : Rat)/2 = (i:Rat) := by
    rw [Rat.natCast_mul, iw, Rat.natCast_ofNat, Rat.mul_comm]
    exact Rat.mul_div_cancel (by decide)
  rw [ck] at ct
  have ct' := transfer (2*i.toNat+1)
  have ck' : ((2*i.toNat+1 : Nat) : Rat)/2 = (i:Rat) + 1/2 := by
    rw [Rat.natCast_add, Rat.natCast_mul, iw, Rat.natCast_ofNat, Rat.div_def]
    grind only
  rw [ck'] at ct'
  have floorA : (i:Rat) ≤ A := Rat.floor_le _
  have ij : i ≤ j := Rat.le_floor_iff.mpr (ct.1 floorA)
  rw [gridPositive mode ha, gridPositive mode hb]
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt positive)
  apply Rat.intCast_le_intCast.mpr
  change i + (increment mode i (A - i)).toNat ≤ j + (increment mode j (B - j)).toNat
  by_cases eq : i = j
  · rw [← eq]
    have fb : (i:Rat) ≤ B := ct.1 floorA
    have inc := increment_order mode i (A-i) (B-i) (by grind) (by grind)
      (by intro h; have := ct.2 (by grind); grind)
      (by intro h; have := ct'.1 (by grind); grind)
      (by intro h; have := ct'.2 (by grind); grind)
    omega
  · have bound (v : Bool) : v.toNat ≤ 1 := by cases v <;> decide
    have := bound (increment mode i (A-i))
    omega

private theorem scale_mono {a b : Int} (h : a ≤ b) : binaryScale a ≤ binaryScale b := by
  have he : b = ((b - a).toNat : Int) + a := by omega
  conv => rhs; rw [he, binaryScale_add]
  have hp : (1:Rat) ≤ binaryScale ((b-a).toNat : Int) := by
    simp only [binaryScale, Rat.zpow_natCast]
    rw [← Rat.natCast_ofNat (a:=2), ← Rat.natCast_pow]
    exact (Rat.natCast_le_natCast (a:=1)).mpr (Nat.two_pow_pos _)
  simpa only [Rat.one_mul] using
    Rat.mul_le_mul_of_nonneg_right hp (Rat.le_of_lt (binaryScale_pos a))

private theorem exactScale (e : Int) (n : Nat) :
    (((2 ^ n : Nat) : Int) : Rat) * binaryScale e = binaryScale ((n : Int)+e) := by
  rw [binaryScale_add, Rat.intCast_natCast]
  simp [binaryScale, Rat.zpow_natCast]

private theorem rounded_binade (mode : RoundingMode) (a : Rat) (ha : 0 < a) (p : Nat) (hp : 0 < p) :
    binaryScale (binaryExponent a) ≤ (roundPrecision mode p a).value ∧
      (roundPrecision mode p a).value ≤ binaryScale (binaryExponent a + 1) := by
  let e := binaryExponent a
  let step := binaryScale (e+1-p)
  let lo := binaryScale e
  let hi := binaryScale (e+1)
  obtain ⟨lower, upper⟩ := binaryExponent_bounds a (Rat.ne_of_gt ha)
  rw [Rat.abs_of_nonneg (Rat.le_of_lt ha)] at lower upper
  have hstep := binaryScale_pos (e+1-p)
  have loEq : (((2^(p-1) : Nat) : Int) : Rat) * step = lo := by
    rw [exactScale]
    congr 1
    omega
  have hiEq : (((2^p : Nat) : Int) : Rat) * step = hi := by
    rw [exactScale]
    congr 1
    omega
  have loFix := congrArg Rounded.value (roundGrid_onGrid mode step (Rat.ne_of_gt hstep) (2^(p-1) : Nat))
  have hiFix := congrArg Rounded.value (roundGrid_onGrid mode step (Rat.ne_of_gt hstep) (2^p : Nat))
  simp only [loEq] at loFix
  simp only [hiEq] at hiFix
  change lo ≤ (roundGrid mode step a).value ∧ (roundGrid mode step a).value ≤ hi
  rw [← loFix, ← hiFix]
  refine ⟨grid_le_cuts mode step _ _ hstep (Rat.le_of_lt (binaryScale_pos _)) (Rat.le_of_lt ha) ?_,
    grid_le_cuts mode step _ _ hstep (Rat.le_of_lt ha) (Rat.le_of_lt (binaryScale_pos _)) ?_⟩
  · intro j
    exact ⟨fun h => Rat.le_trans h lower, fun h => Std.lt_of_lt_of_le h lower⟩
  · intro j
    exact ⟨fun h => Rat.le_trans h (Rat.le_of_lt upper), fun h => Std.lt_trans h upper⟩

private theorem rounded_nonpos (mode : RoundingMode) (z : Rat) (hz : z ≤ 0) (p : Nat) :
    (roundPrecision mode p z).value ≤ 0 := by
  by_cases eq : z = 0
  · subst z
    let step := binaryScale (binaryExponent 0 + 1 - p)
    have fix := roundGrid_onGrid mode step (Rat.ne_of_gt (binaryScale_pos _)) 0
    change (roundGrid mode step 0).value ≤ 0
    simp only [Rat.intCast_zero, Rat.zero_mul] at fix
    rw [fix]
    exact Rat.le_refl
  · have negative : z < 0 := Rat.lt_of_le_of_ne hz eq
    let step := binaryScale (binaryExponent z + 1 - p)
    have spos : 0 < step := binaryScale_pos _
    have sign : 0 ≤ -z / step := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr spos))
    have qpos : 0 ≤ (-z / step).floor := Rat.le_floor_iff.mpr sign
    obtain h | h := roundGrid_endpoints mode step z
    all_goals
      simp only [negative, decide_true, ite_true] at h
      change (roundGrid mode step z).value ≤ 0
      rw [h]
      apply (show ∀ {v : Rat}, 0 ≤ v → -v ≤ 0 by intro v hv; grind only)
      apply Rat.mul_nonneg _ (Rat.le_of_lt spos)
      exact Rat.intCast_nonneg.mpr (by omega)

private theorem square_lt' {a b : Rat} (aPos : 0 ≤ a) (h : a < b) : a*a < b*b :=
  Std.lt_of_le_of_lt (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h) aPos)
      (Rat.mul_lt_mul_of_pos_right h (Std.lt_of_le_of_lt aPos h))

private theorem square_le {a b : Rat} (aPos : 0 ≤ a) (h : a ≤ b) : a*a ≤ b*b :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h aPos)
      (Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans aPos h))

private theorem cmp_gt {a b : Rat} : compareOfLessAndEq a b = .gt ↔ b < a := by
  unfold compareOfLessAndEq
  split <;> (try split) <;> grind only

private theorem cmp_le {a b : Rat} : compareOfLessAndEq a b ≠ .gt ↔ a ≤ b := by
  rw [← Rat.not_lt, ← cmp_gt]

/-- **Source:** Russinoff §7.3, Lemmas 7.16 and 7.18.
**Statement:** A guard-grid cut has equivalent three-way comparisons to the
root approximation and, after squaring, to the positive radicand.
**Proof:** Shift the integer cut index onto the finer coarse grid.
**Formalization:** At least two guard bits in the approximation make every target
half-step an exact multiple of the coarse grid. -/
theorem cut_root_compare (x : Rat) (hx : 0 < x) (p k j : Nat) (depth : p+1 ≤ k) :
    let step := binaryScale (rootShift x - p)
    let c := ((j:Rat)/2)*step
    compareOfLessAndEq (c*c) x = compareOfLessAndEq c (rootApprox x k) := by
  let extra := k-(p+1)
  let e := rootShift x
  have hexp : e-p = ((extra : Int) + (e - k)) + 1 := by dsimp [extra]; omega
  have stepEq : binaryScale (e-p) =
      ((((2^extra : Nat) : Int) : Rat) * binaryScale (e-k)) * 2 := by
    rw [exactScale, hexp, binaryScale_add]
    rfl
  have eq : ((j:Rat)/2)*binaryScale (e-p) = ((j * 2^extra : Nat) : Rat)*binaryScale (e-k) := by
    rw [stepEq, Rat.natCast_mul, Rat.intCast_natCast, Rat.div_def]
    grind only
  change compareOfLessAndEq ((((j:Rat)/2)*binaryScale (e-p))*(((j:Rat)/2)*binaryScale (e-p))) x =
    compareOfLessAndEq (((j:Rat)/2)*binaryScale (e-p)) _
  rw [eq]
  exact rootApprox_compare_grid x hx k (j*2^extra)

/-- **Source:** Russinoff, Chapter 7, §7.3, Lemma 7.17.
**Statement:** If rational squares bracket a positive radicand, rounding the odd-root reference
falls between rounding the two rational endpoints at the target precision.
**Proof:** At the root binade, compare each integer and half-integer rounding boundary by
squaring. The guarded odd bit preserves these comparisons. Endpoints in other binades are
handled by their binade bounds; a negative lower endpoint rounds nonpositively.
**Formalization:** Internal precision is `k+1` and target precision is `p`; the hypothesis
is the two-extra-bits condition. The inequality holds for every implemented rounding mode. -/
theorem rootApprox_round_bracket (mode : RoundingMode) (x l h : Rat) (p k : Nat)
    (hx : 0 < x) (hh : 0 < h) (hp : 0 < p) (depth : p+1 ≤ k)
    (lowerSquare : l*l ≤ x) (upperSquare : x ≤ h*h) :
    (roundPrecision mode p l).value ≤ (roundPrecision mode p (rootApprox x k)).value ∧
      (roundPrecision mode p (rootApprox x k)).value ≤ (roundPrecision mode p h).value := by
  let e := rootShift x
  let low := binaryScale (e-1)
  let high := binaryScale e
  let step := binaryScale (e-p)
  let y := rootApprox x k
  obtain ⟨lowsq, highsq, lowy, highy⟩ := rootApprox_range x hx k (by omega)
  change low*low ≤ x at lowsq
  change x < high*high at highsq
  change low ≤ y at lowy
  change y < high at highy
  have lowPos : 0 < low := binaryScale_pos _
  have highPos : 0 < high := binaryScale_pos _
  have yPos : 0 < y := Std.lt_of_lt_of_le lowPos lowy
  have upperH : low ≤ h := by
    apply Rat.not_lt.mp
    intro bad
    have := square_lt' (Rat.le_of_lt hh) bad
    grind only
  have lowerL : l < high := by
    apply Rat.not_le.mp
    intro bad
    have := square_le (Rat.le_of_lt highPos) bad
    grind only
  have expoWithin {z : Rat} (hl : low ≤ z) (hu : z < high) : binaryExponent z = e-1 :=
    exponent_of_interval (Std.lt_of_lt_of_le lowPos hl) hl (by simpa only [Int.sub_add_cancel] using hu)
  have ey := expoWithin lowy highy
  have ⟨yLower, yUpper⟩ := rounded_binade mode y yPos p hp
  rw [ey] at yLower yUpper
  rw [Int.sub_add_cancel] at yUpper
  have sameStep {z : Rat} (ez : binaryExponent z = e-1) :
      roundPrecision mode p z = roundGrid mode step z := by
    simp only [roundPrecision, ez, Int.sub_add_cancel, step]
  have stepPos : 0 < step := binaryScale_pos _
  have cuts (j : Nat) :
      let c := ((j:Rat)/2)*step
      0 ≤ c ∧ (c*c ≤ x ↔ c ≤ y) ∧ (c*c < x ↔ c < y) := by
    have eq := cut_root_compare x hx p k j depth
    let c := ((j:Rat)/2)*step
    change compareOfLessAndEq (c*c) x = compareOfLessAndEq c y at eq
    refine ⟨Rat.mul_nonneg ?_ (Rat.le_of_lt stepPos), ?_, ?_⟩
    · rw [Rat.div_def]
      exact Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)
    · change (c*c ≤ x ↔ c ≤ y)
      rw [← cmp_le, ← cmp_le, eq]
    · rw [← compareOfLessAndEq_eq_lt, ← compareOfLessAndEq_eq_lt, eq]
  constructor
  · by_cases nonpos : l ≤ 0
    · exact Rat.le_trans (rounded_nonpos mode l nonpos p) (Rat.le_trans (Rat.le_of_lt lowPos) yLower)
    have lPos := Rat.not_le.mp nonpos
    by_cases below : l < low
    · obtain ⟨el, _⟩ := binaryExponent_bounds l (Rat.ne_of_gt lPos)
      rw [Rat.abs_of_nonneg (Rat.le_of_lt lPos)] at el
      have bin : binaryExponent l + 1 ≤ e-1 := by
        apply Classical.byContradiction
        intro no
        have := scale_mono (show e-1 ≤ binaryExponent l by omega)
        change l < binaryScale (e-1) at below
        grind only
      exact Rat.le_trans (rounded_binade mode l lPos p hp).2 (Rat.le_trans (scale_mono bin) yLower)
    rw [sameStep (expoWithin (Rat.not_lt.mp below) lowerL), sameStep ey]
    apply grid_le_cuts mode step _ _ stepPos (Rat.le_of_lt lPos) (Rat.le_of_lt yPos)
    intro j
    obtain ⟨cpos, le, lt⟩ := cuts j
    exact ⟨fun hl => le.mp (Rat.le_trans (square_le cpos hl) lowerSquare),
      fun hl => lt.mp (Std.lt_of_lt_of_le (square_lt' cpos hl) lowerSquare)⟩
  · by_cases above : high ≤ h
    · obtain ⟨_, eh⟩ := binaryExponent_bounds h (Rat.ne_of_gt hh)
      rw [Rat.abs_of_nonneg (Rat.le_of_lt hh)] at eh
      have bin : e ≤ binaryExponent h := by
        apply Classical.byContradiction
        intro no
        have := scale_mono (show binaryExponent h + 1 ≤ e by omega)
        change binaryScale e ≤ h at above
        grind only
      exact Rat.le_trans yUpper (Rat.le_trans (scale_mono bin) (rounded_binade mode h hh p hp).1)
    rw [sameStep ey, sameStep (expoWithin upperH (Rat.not_le.mp above))]
    apply grid_le_cuts mode step _ _ stepPos (Rat.le_of_lt yPos) (Rat.le_of_lt hh)
    intro j
    obtain ⟨_, le, lt⟩ := cuts j
    constructor
    · intro hy
      have inner := le.mpr hy
      apply Rat.not_lt.mp
      intro bad
      have := square_lt' (Rat.le_of_lt hh) bad
      grind only
    · intro hy
      have inner := lt.mpr hy
      apply Rat.not_le.mp
      intro bad
      have := square_le (Rat.le_of_lt hh) bad
      grind only

end FormalArithmetic.Float
