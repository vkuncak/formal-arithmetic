import FormalArithmetic.SRT.Root8Bounds

/-!
# Root bounds after any number of digits

A bound on the next digit is useful only while the root stays in the
range where its table row applies. Measure the distance from each
endpoint in units of the current place. For an interior root that
distance is a positive integer, leaving room for the next digit. At
an endpoint the digit must point inward or leave the root unchanged.
The same integer distances identify the initial roots with the grid
points that name their rows.

## From allowable digits to a bracket on the answer

Every cycle adds an integer number of next-digit places. An interior
root has a distance to each endpoint that is a positive integer
multiple of its current place. In radix 8, the largest single move is
only four eighths of that place. At an endpoint the proof instead
uses the sign of the residual to constrain the next digit. This is
the range argument needed to keep using the stored row.

For example, `root8` with radicand $1/2$ and six digits has partial
root $Q=46341/65536$ and place $u=1/262144$. The exact decoding
theorem `root8_represents` captures everything still stored in the
signed residual. From the separate residual proof `root8_run_bound`,
`root8_squared` yields

$$
\left(Q-\frac{4}{7\cdot 262144}\right)^2
\le \frac12
\le
\left(Q+\frac{4}{7\cdot 262144}\right)^2 .
$$

The bound thus locates the square root using rational arithmetic alone.
Compare Russinoff §10.4, Lemma 10.10, and §10.6, Lemma 10.16. The
radix-4 driver has the corresponding result `root4_squared_bounds`.
Chapter 7's `FormalArithmetic.Float.rootApprox_round_bracket` is the
rounding contract for the odd-rounded root approximation.
-/

namespace FormalArithmetic.SRT

private def grid (s : State) : Prop :=
  ∃ low high : Nat, s.value-1/2 = (low : Rat)*s.place ∧ 1-s.value = (high : Rat)*s.place

private def nextDigit (stage : Fin 3) (b : Fin 33) (s : State) : Int :=
  root8Digit stage b (128*(8*s.remainder)).floor

private def next (stage : Fin 3) (b : Fin 33) (s : State) : State :=
  rootStep 8 s (nextDigit stage b s)

private theorem digit_size (stage : Fin 3) (b : Fin 33) (s : State) :
    -4 ≤ nextDigit stage b s ∧ nextDigit stage b s ≤ 4 := by
  dsimp [nextDigit,root8Digit]
  have := selectIndex_le (root8Threshold stage b) (128*(8*s.remainder)).floor 8
  omega

private theorem idx_ge_hit (m : Nat → Int) (A : Int) {i n : Nat} (hi : i < n) (h : m i ≤ A) :
    i+1 ≤ selectIndex m A n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold selectIndex
    split
    · omega
    · rename_i hn
      have : i < n := by by_cases eq : i = n <;> grind
      exact ih this

private theorem idx_le_miss (m : Nat → Int) (A : Int) (i n : Nat)
    (h : ∀ j, i ≤ j → j < n → ¬m j ≤ A) : selectIndex m A n ≤ i := by
  induction n with
  | zero => exact Nat.zero_le i
  | succ n ih =>
    unfold selectIndex
    split
    · rename_i hit
      by_cases hi : i ≤ n
      · exact False.elim (h n hi (by omega) hit)
      · omega
    · exact ih (fun j hj hj' => h j hj (by omega))

private theorem signs (stage : Fin 3) (b : Fin 33) (s : State) :
    (0 ≤ s.remainder → 0 ≤ nextDigit stage b s) ∧
    (s.remainder < 0 → nextDigit stage b s ≤ 0) := by
  have table : ∀ e : Fin 3, ∀ b : Fin 33, root8Threshold e b 3 ≤ 0 ∧
      ∀ i : Fin 8, 4 ≤ i.val → 0 ≤ root8Threshold e b i := by decide +kernel
  let W := 128*(8*s.remainder)
  let m := root8Threshold stage b
  constructor
  · intro hl
    have hz : (0 : Int) ≤ W.floor := Rat.le_floor_iff.mpr (by dsimp [W]; grind)
    have hit := Int.le_trans (table stage b).1 hz
    have hh := idx_ge_hit m W.floor (i := 3) (n := 8) (by decide) hit
    change 0 ≤ -4 + ((selectIndex m W.floor 8 : Nat) : Int)
    omega
  · intro hh
    have hz : W.floor < (0 : Int) := Rat.floor_lt_iff.mpr (by dsimp [W]; grind)
    have miss : ∀ j, 4 ≤ j → j < 8 → ¬m j ≤ W.floor := by
      intro j hj hJ
      have c := (table stage b).2 ⟨j,hJ⟩ hj
      change 0 ≤ m j at c
      omega
    have idx := idx_le_miss m W.floor 4 8 miss
    change -4 + ((selectIndex m W.floor 8 : Nat) : Int) ≤ 0
    omega

private theorem in_range (s : State) (hu : 0 ≤ s.place) (gr : grid s) :
    1/2 ≤ s.value ∧ s.value ≤ 1 := by
  obtain ⟨l,h,hl,hh⟩ := gr
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := l)) hu
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := h)) hu
  grind

private theorem next_grid (x : Rat) (stage : Fin 3) (b : Fin 33) (s : State) (hu : 0 < s.place)
    (hx : s.value^2+s.place*s.remainder = x) (xl : 1/4 ≤ x) (xh : x < 1) (gr : grid s) :
    grid (next stage b s) := by
  obtain ⟨l,h,hl,hh⟩ := gr
  let k := nextDigit stage b s
  have ⟨kl,kh⟩ := digit_size stage b s
  change -4 ≤ k at kl
  change k ≤ 4 at kh
  have l' : 0 ≤ 8*(l : Int)+k := by
    by_cases eq : l = 0
    · subst l
      have q : s.value = 1/2 := by grind
      have rem : 0 ≤ s.remainder := by
        apply Decidable.byContradiction
        intro hn
        have neg : s.remainder < 0 := by grind
        have m := Rat.mul_lt_mul_of_pos_left neg hu
        rw [q] at hx; grind
      have hk := (signs stage b s).1 rem
      change 0 ≤ k at hk
      omega
    · omega
  have h' : 0 ≤ 8*(h : Int)-k := by
    by_cases eq : h = 0
    · subst h
      have q : s.value = 1 := by grind
      have rem : s.remainder < 0 := by
        apply Decidable.byContradiction
        intro hn
        have nonneg : 0 ≤ s.remainder := by grind
        have m := Rat.mul_nonneg (Rat.le_of_lt hu) nonneg
        rw [q] at hx; grind
      have hk := (signs stage b s).2 rem
      change k ≤ 0 at hk
      omega
    · omega
  refine ⟨(8*(l : Int)+k).toNat, (8*(h : Int)-k).toNat, ?_, ?_⟩
  · have eq := congrArg (fun z : Int => (z : Rat)) (Int.toNat_of_nonneg l')
    simp only [Rat.intCast_natCast, Rat.intCast_add, Rat.intCast_mul] at eq
    rw [eq]
    change s.value + (s.place/8)*(k : Rat) - 1/2 = _
    change _ = _*(s.place/8)
    grind
  · have eq := congrArg (fun z : Int => (z : Rat)) (Int.toNat_of_nonneg h')
    simp only [Rat.intCast_natCast, Rat.intCast_sub, Rat.intCast_mul] at eq
    rw [eq]
    change 1 - (s.value + (s.place/8)*(k : Rat)) = _
    change _ = _*(s.place/8)
    grind

private theorem first_grid (x : Rat) (xh : x < 1) : grid (root8 x 1) := by
  let s := rootInit x
  let k := nextDigit 0 32 s
  have ⟨l,h⟩ := digit_size 0 32 s
  have nonpos : k ≤ 0 := (signs 0 32 s).2 (by change x-1 < 0; grind)
  change -4 ≤ k at l
  refine ⟨(4+k).toNat, (-k).toNat, ?_, ?_⟩
  · have eq := congrArg (fun z : Int => (z : Rat)) (Int.toNat_of_nonneg (show 0 ≤ 4+k by omega))
    simp only [Rat.intCast_natCast, Rat.intCast_add] at eq
    rw [eq]
    change 1 + 1/8*(k : Rat) - 1/2 = _*(1/8)
    grind
  · have eq := congrArg (fun z : Int => (z : Rat)) (Int.toNat_of_nonneg (show 0 ≤ -k by omega))
    simp only [Rat.intCast_natCast, Rat.intCast_neg] at eq
    rw [eq]
    change 1 - (1 + 1/8*(k : Rat)) = _*(1/8)
    grind

private theorem anchor_bin (b : Fin 33) : root8Bin (root8Anchor b) = b := by
  have cert : ∀ b : Fin 33, root8Bin (root8Anchor b) = b := by decide +kernel
  exact cert b

private theorem root_on_grid (s : State) (gr : grid s) (units : Nat)
    (hu : s.place = (units : Rat)/64) (hp : 0 < s.place) :
    s.value = root8Anchor (root8Bin s.value) ∧ (root8Bin s.value).val % units = 0 := by
  have hq := (in_range s (Rat.le_of_lt hp) gr).2
  obtain ⟨l,h,hl,hh⟩ := gr
  have bound : ((l*units : Nat) : Rat) ≤ ((32 : Nat) : Rat) := by
    simp only [Rat.natCast_mul]; rw [hu] at hl; grind
  have cut : l*units < 33 := by have := Rat.natCast_le_natCast.mp bound; omega
  let b : Fin 33 := ⟨l*units,cut⟩
  have eq : s.value = root8Anchor b := by
    dsimp [root8Anchor,b]
    simp only [Rat.natCast_mul]
    rw [hu] at hl
    grind
  rw [eq, anchor_bin]
  exact ⟨rfl, Nat.mul_mod_left _ _⟩

private theorem floorBounds (w : Rat) :
    (w.floor : Rat)-1 ≤ w ∧ w ≤ (w.floor : Rat)+1 := by
  have := Rat.floor_le w
  have hh := Rat.lt_floor_add_one w
  simp only [Rat.intCast_add, Rat.intCast_one] at hh
  grind

private theorem next_tail (stage : Fin 3) (b : Fin 33) (s : State) (u : 0 < s.place) (anchor : Rat)
    (l : anchor - (4/7)*(1/64-s.place) ≤ s.value)
    (h : s.value ≤ anchor + (4/7)*(1/64-s.place)) :
    let t := next stage b s
    anchor - (4/7)*(1/64-t.place) ≤ t.value ∧ t.value ≤ anchor + (4/7)*(1/64-t.place) := by
  obtain ⟨a,z⟩ := digit_size stage b s
  have qr := Rat.intCast_le_intCast.mpr a
  have Qr := Rat.intCast_le_intCast.mpr z
  have l' := Rat.mul_le_mul_of_nonneg_left qr (Rat.le_of_lt u)
  have h' := Rat.mul_le_mul_of_nonneg_left Qr (Rat.le_of_lt u)
  dsimp [next,rootStep]
  grind

private structure Stable (anchor : Rat) (s : State) : Prop where
  coordinates : grid s
  bound : RootBound (4/7) s
  positive : 0 < s.place
  small : s.place ≤ 1/64
  stage : (s.value = anchor ∧ s.place = 1/64) ∨ s.place ≤ 1/512
  low : anchor - (4/7)*(1/64-s.place) ≤ s.value
  high : s.value ≤ anchor + (4/7)*(1/64-s.place)

private theorem stable_loop (x : Rat) (xl : 1/4 ≤ x) (xh : x < 1) (n : Nat) :
    Stable (root8Anchor (root8Bin (root8 x 2).value)) (root8 x (n+2)) := by
  let s₁ := root8 x 1
  let s₂ := root8 x 2
  let b := root8Bin s₂.value
  have first := first_grid x xh
  have p1 : s₁.place = 1/8 := rfl
  have b1 := root_on_grid s₁ first 8 (by rw [p1]; decide +kernel) (by rw [p1]; decide +kernel)
  have ok1 := root8_initial_bound x xl xh
  have eff := floorBounds (128*(8*s₁.remainder))
  have ok2 : RootBound (4/7) s₂ := root8_second_bound s₁ _ b1.2 b1.1 p1 _ eff.1 eff.2 ok1
  have gr2 : grid s₂ := next_grid x 1 _ s₁ (by rw [p1]; decide +kernel) (root8_represents x 1) xl xh first
  have p2 : s₂.place = 1/64 := by change (1/8 : Rat)/8 = 1/64; decide +kernel
  have bp := (root_on_grid s₂ gr2 1 (by rw [p2]; decide +kernel) (by rw [p2]; decide +kernel)).1
  change s₂.value = root8Anchor b at bp
  induction n with
  | zero =>
    change Stable (root8Anchor b) s₂
    refine ⟨gr2, ok2, ?_, ?_, Or.inl ⟨bp,p2⟩, ?_, ?_⟩
    · rw [p2]; decide +kernel
    · rw [p2]; decide +kernel
    · rw [p2,bp]; grind
    · rw [p2,bp]; grind
  | succ n ih =>
    let s := root8 x (n+2)
    change Stable (root8Anchor b) s at ih
    change Stable (root8Anchor b) (next 2 b s)
    have ⟨qlo,qhi⟩ := in_range s (Rat.le_of_lt ih.positive) ih.coordinates
    have ⟨l,h⟩ := floorBounds (128*(8*s.remainder))
    have ok : RootBound (4/7) (next 2 b s) := by
      rcases ih.stage with hj | hj
      · exact root8_third_bound s b hj.1 hj.2 _ l h ih.bound
      · exact root8_stable_bound s b (Rat.le_of_lt ih.positive) hj qlo qhi ih.low ih.high _ l h ih.bound
    have gr := next_grid x 2 b s ih.positive (root8_represents x (n+2)) xl xh ih.coordinates
    have tail := next_tail 2 b s ih.positive _ ih.low ih.high
    have pos := ih.positive
    have hm := ih.small
    have place : (next 2 b s).place = s.place/8 := rfl
    exact ⟨gr, ok, by grind, by grind, Or.inr (by grind), tail.1, tail.2⟩

/-- **Source:** Lemma 10.16.
**Statement:** Every iteration maintains the scaled residual invariant for each normalized radicand.
**Proof:** Certify the two warm-up computations, then induct while keeping integer grid distances
and both sides of the reachable anchor strip.
**Formalization:** The theorem applies to the executable driver, with no selector or row assumptions. -/
theorem root8_run_bound (x : Rat) (xl : 1/4 ≤ x) (xh : x < 1) (j : Nat) :
    RootBound (4/7) (root8 x j) := by
  cases j with
  | zero => dsimp [RootBound,root8,rootInit]; grind
  | succ j =>
    cases j with
    | zero => exact root8_initial_bound x xl xh
    | succ n => exact (stable_loop x xl xh n).bound

/-- **Source:** Eqs. (10.15)–(10.17).
**Statement:** Each emitted root digit contracts the place by a factor of eight.
**Proof:** The two warm-up steps and the subsequent loop use the same place update.
**Formalization:** Use natural exponents of the positive rational one eighth. -/
theorem root8_place (x : Rat) (j : Nat) : (root8 x j).place = (1/8)^j := by
  cases j with
  | zero => change (1 : Rat) = (1/8)^0; decide +kernel
  | succ j =>
    cases j with
    | zero => change (1/8 : Rat) = (1/8)^1; decide +kernel
    | succ j =>
      induction j with
      | zero => change (1/8 : Rat)/8 = (1/8)^2; decide +kernel
      | succ j ih =>
        change (root8 x (j+2)).place / 8 = (1/8)^((j+2)+1)
        rw [ih, Rat.pow_succ]
        grind

/-- **Source:** Lemmas 10.10 and 10.16.
**Statement:** The computed root after any number of radix-8 digits brackets the normalized
radicand between squares at distance four sevenths of a place from the current approximation.
**Proof:** Combine exact decoding, the certified residual bounds, and the geometric place formula.
**Formalization:** The contract involves rational squares and applies to nonsquare inputs. -/
theorem root8_squared (x : Rat) (xl : 1/4 ≤ x) (xh : x < 1) (j : Nat) :
    let q := (root8 x j).value
    (q - (4/7)*(1/8)^j)^2 ≤ x ∧ x ≤ (q + (4/7)*(1/8)^j)^2 := by
  have pos : 0 ≤ (root8 x j).place := by
    rw [root8_place]; apply Rat.pow_nonneg; decide +kernel
  have bounds := root_squared_bounds x (4/7) _ (root8_represents x j) pos (root8_run_bound x xl xh j)
  rwa [root8_place] at bounds

end FormalArithmetic.SRT
