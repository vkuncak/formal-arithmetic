import FormalArithmetic.SRT.Recurrence

/-!
# Signed digit selection

A hardware selector sees only a short estimate of the remainder. Near
a decision boundary, the same estimate can stand for several exact
remainders. Overlapping safe digit intervals let one decision work
for them all. The selector starts with a lowest possible digit and
checks thresholds from high to low, choosing the upper digit on
equality. On an integer grid, a failed comparison leaves a one-unit
gap that the proof uses to allow for error in the estimate.

## Why a short estimate can choose the digit

For a positive divisor $d$, a digit $k$ is safe when the shifted residual
lies in $[(k-\rho)d,(k+\rho)d]$. Neighboring intervals overlap. For
radix 4 with $d=1$ and $\rho=2/3$, the safe regions for digits zero and
one overlap from $1/3$ to $2/3$. At shifted residual $1/2$ either
digit works. The next residual is $1/2$ if the circuit selects zero
and $-1/2$ if it selects one. Both remain inside the required interval
$[-2/3,2/3]$.

A table places each threshold in such an overlap and allows for the
estimate's error. Write $W$ for the exact shifted residual in estimate
units, $A$ for the integer estimate, and $m$ for a stored threshold. If
$A$ reaches $m$, then $W\ge m-1$. If $A$ fails to reach $m$, then
$A\le m-1$ and $W\le m$. This explains the extra unit on the lower edge
in `DivBoundary`. For example, $m=4$ accepts $A=4$ even if $W=3$.
That value must still be safe for the higher digit.

The priority comparator `selectIndex` returns the highest accepted
index. `estimate_comparisons` justifies its two branches and
`div_select_admissible` converts those local checks into the selected
digit's residual bound. These are the executable selector and the
corresponding guarantees for Russinoff §10.1, Lemma 10.6.
-/

namespace FormalArithmetic.SRT

/-- **Source:** §§10.1 and 10.4, greatest accepted comparison digit.
**Definition:** Index zero is the default. Boundary number $i$ separates indices $i$ and $i+1$.
**Rationale:** A failed comparison leaves the choice to the lower thresholds.
**Formalization:** Recurse on the number of finite comparisons. -/
def selectIndex (threshold : Nat → Int) (estimate : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => if threshold n ≤ estimate then n + 1 else selectIndex threshold estimate n

/-- **Source:** Lemmas 10.6 and 10.14.
**Statement:** Lower and upper guarantees at every comparison enclose the selected value.
**Proof:** On success use the lower guarantee and the current upper limit. On failure recurse with the upper guarantee.
**Formalization:** The hypotheses apply separately to each threshold; the proof does not require strict monotonicity. -/
theorem selectIndex_bounds (m : Nat → Int) (estimate : Int) (L U : Nat → Rat) (W : Rat)
    (n : Nat) (bottom : L 0 ≤ W) (top : W ≤ U n)
    (accepts : ∀ i < n, m i ≤ estimate → L (i + 1) ≤ W)
    (rejects : ∀ i < n, ¬ m i ≤ estimate → W ≤ U i) :
    L (selectIndex m estimate n) ≤ W ∧ W ≤ U (selectIndex m estimate n) := by
  induction n with
  | zero => exact ⟨bottom, top⟩
  | succ n ih =>
    unfold selectIndex
    split
    next h => exact ⟨accepts n (by omega) h, top⟩
    next h =>
      exact ih (rejects n (by omega) h) (fun i hi => accepts i (by omega)) (fun i hi => rejects i (by omega))

/-- **Source:** §10.1.
**Statement:** A grid estimate of the shifted remainder within one integer unit
induces the two directed comparison guarantees used by the selection theorem.
**Proof:** A failed integer comparison gives a gap of at least one. Translate that inequality to rational arithmetic.
**Formalization:** The permitted one-unit uncertainty works on either side of the exact remainder. -/
theorem estimate_comparisons (A m : Int) (W : Rat)
    (lo : (A : Rat) - 1 ≤ W) (hi : W ≤ (A : Rat) + 1) :
    (m ≤ A → (m : Rat) - 1 ≤ W) ∧ (¬ m ≤ A → W ≤ (m : Rat)) := by
  constructor
  · intro h
    have := Rat.intCast_le_intCast.mpr h
    grind
  · intro h
    have gap : A + 1 ≤ m := by omega
    have := Rat.intCast_le_intCast.mpr gap
    simp only [Rat.intCast_add, Rat.intCast_one] at this
    grind

/-- **Source:** Eq. (10.13).
**Statement:** Endpoint checks bound a linear function throughout a divisor bin.
**Proof:** Split on the sign of the slope and multiply the endpoint inequalities in the appropriate order.
**Formalization:** Work over exact rationals. -/
theorem linear_on_bin (c left right d a b : Rat) (hl : left ≤ d) (hr : d ≤ right)
    (al : a ≤ c * left) (ar : a ≤ c * right) (bl : c * left ≤ b) (br : c * right ≤ b) :
    a ≤ c * d ∧ c * d ≤ b := by
  rcases (Rat.le_total : 0 ≤ c ∨ c ≤ 0) with pos | neg
  · have l := Rat.mul_le_mul_of_nonneg_left hl pos
    have r := Rat.mul_le_mul_of_nonneg_left hr pos
    grind
  · have pos : 0 ≤ -c := by grind
    have l := Rat.mul_le_mul_of_nonneg_left hl pos
    have r := Rat.mul_le_mul_of_nonneg_left hr pos
    grind

/-- **Source:** Eqs. (10.8) and (10.14).
**Definition:** Validate the threshold separating adjacent digits at one divisor value,
in integer estimate units. The upward and downward margins differ by one grid unit.
**Rationale:** One unit of headroom covers estimate error at the lower endpoint.
**Formalization:** Use scaled integers for table entries and exact rationals for the theoretical intervals. -/
def DivBoundary (scale d ρ k : Rat) (m : Int) : Prop :=
  (k - ρ) * (scale * d) + 1 ≤ (m : Rat) ∧
  (m : Rat) ≤ (k - 1 + ρ) * (scale * d)

/-- **Source:** Eqs. (10.8) and (10.14).
**Definition:** Decide the two boundary comparisons.
**Rationale:** The certificates check concrete cells by evaluation.
**Formalization:** Use the conjunction decision procedure. -/
instance divBoundaryDecidable (scale d ρ k : Rat) (m : Int) : Decidable (DivBoundary scale d ρ k m) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **Source:** Eq. (10.13).
**Statement:** It suffices to certify each table comparison at the two divisor endpoints.
**Proof:** Apply the endpoint lemma to each of the two slopes.
**Formalization:** The grid scale is included in each slope. -/
theorem divBoundary_on_bin {scale left right d ρ k : Rat} {m : Int}
    (hl : left ≤ d) (hr : d ≤ right)
    (a : DivBoundary scale left ρ k m) (b : DivBoundary scale right ρ k m) :
    DivBoundary scale d ρ k m := by
  obtain ⟨al, ar⟩ := a
  obtain ⟨bl, br⟩ := b
  constructor
  · let c := (k - ρ) * scale
    obtain ⟨_, h⟩ := linear_on_bin c left right d (min (c * left) (c * right)) (m - 1)
      hl hr (by grind) (by grind) (by dsimp [c]; grind) (by dsimp [c]; grind)
    dsimp [c] at h; grind
  · let c := (k - 1 + ρ) * scale
    obtain ⟨h, _⟩ := linear_on_bin c left right d (m : Rat) (max (c * left) (c * right))
      hl hr (by dsimp [c]; grind) (by dsimp [c]; grind) (by grind) (by grind)
    dsimp [c] at h; grind

/-- **Source:** Lemma 10.6.
**Statement:** Certifying each table boundary and the two outermost limits yields a
correct digit for every input remainder, including ties and the two saturated digits.
**Proof:** Translate table cell acceptance or rejection into an interval endpoint guarantee and apply the selection theorem.
**Formalization:** Use positive scale cancellation to state the conclusion in remainder units. -/
theorem div_select_admissible (m : Nat → Int) (A : Int) (r d ρ scale : Rat)
    (s : State) (low : Int) (n : Nat) (hs : 0 < scale)
    (bottom : ((low : Rat) - ρ) * d ≤ r * s.remainder)
    (top : r * s.remainder ≤ ((low : Rat) + n + ρ) * d)
    (lo : (A : Rat) - 1 ≤ scale * (r * s.remainder))
    (hi : scale * (r * s.remainder) ≤ (A : Rat) + 1)
    (table : ∀ i < n, DivBoundary scale d ρ ((low : Rat) + i + 1) (m i)) :
    DivAdmissible r d ρ s (low + (selectIndex m A n : Nat)) := by
  let L (i : Nat) := ((low : Rat) + i - ρ) * d
  let U (i : Nat) := ((low : Rat) + i + ρ) * d
  have h := selectIndex_bounds m A L U (r * s.remainder) n (by dsimp [L]; grind) top
  have canc {a b : Rat} (h : scale * a ≤ scale * b) : a ≤ b := by
    apply Decidable.byContradiction
    intro hn
    have hab : b < a := by grind
    have := Rat.mul_lt_mul_of_pos_left hab hs
    grind
  have ha : ∀ i < n, m i ≤ A → L (i + 1) ≤ r * s.remainder := by
    intro i inf hit
    have cert := (table i inf).1
    have bound := (estimate_comparisons A (m i) _ lo hi).1 hit
    apply canc
    dsimp [L]
    grind
  have hb : ∀ i < n, ¬ m i ≤ A → r * s.remainder ≤ U i := by
    intro i inf miss
    have cert := (table i inf).2
    have bound := (estimate_comparisons A (m i) _ lo hi).2 miss
    apply canc
    dsimp [U]
    grind
  have hh := h ha hb
  dsimp [L, U] at hh
  dsimp [DivAdmissible]
  simpa [Rat.intCast_natCast] using hh
end FormalArithmetic.SRT
