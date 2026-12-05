import FormalArithmetic.SRT.Selection

/-!
# Comparing square-root digits

For division the cost of changing the quotient by one digit depends
on a fixed divisor. For square root the same change has a different
effect at each partial root $Q$, since the quantity being approximated
is squared. At current place $u$, the edge for $z=k\pm\rho$ is
$2zQ+z^2u/r$. The selector compares an estimate of the shifted
remainder with a scaled threshold. Separate allowances for passing
and failing a comparison cover both approximate adders and the
exact initial comparison.

## How a candidate digit changes the square

Let $u'=u/r$ be the next place. A candidate digit $k$ sets the next
partial root to $Q+ku'$. To allow a root error of $\rho u'$, compare the
radicand with the squares at $Q+(k-\rho)u'$ and $Q+(k+\rho)u'$.
Subtracting $Q^2$ and dividing by $u'$ gives the two values computed by
`rootEdge`. The quantity between those edges is $rR$ because the state's
decoding equation is $x-Q^2=uR$.

Both the current $Q$ and the place $u$ affect these comparisons. This
is why a root table needs a partial-root index and why its early rows,
when the place is large, deserve separate checks. See Eq. (10.18) and
Lemma 10.14 in Russinoff §10.4. `root_select_admissible` proves that
the priority comparator picks an allowed digit once the thresholds
and the estimate satisfy their directed bounds. The bound on the
current residual provides the two outermost edges through
`root_outer_edges`, including the case where the selector falls
through to the lowest digit.

At initialization an exact comparison to an integer threshold $m$ can
use the floor of the exact scaled residual $W$. The test
$m\le\lfloor W\rfloor$ has the same outcome as $m\le W$.
`floor_hit_miss` provides the corresponding two guarantees with zero
margin, which the first radix-8 root cycle uses.
-/

namespace FormalArithmetic.SRT

/-- **Source:** Eqs. (10.18)–(10.19).
**Definition:** Evaluate a root digit's upper or lower selection edge at an offset digit.
**Rationale:** The digit offset is the digit plus or minus the redundancy factor.
**Formalization:** The place of the next digit is the current place divided by the radix. -/
def rootEdge (r : Rat) (s : State) (z : Rat) : Rat :=
  2*z*s.value + z^2*(s.place/r)

/-- **Source:** Lemma 10.13.
**Statement:** The current residual bound supplies the two extreme selection edges.
**Proof:** Substitute the redundancy equation and clear the positive radix.
**Formalization:** Supply the digit amplitude as a rational to state the endpoint identity. -/
theorem root_outer_edges (r ρ a : Rat) (s : State) (hr : 0 < r)
    (ha : (r-1)*ρ = a) (h : RootBound ρ s) :
    rootEdge r s (-a-ρ) ≤ r*s.remainder ∧ r*s.remainder ≤ rootEdge r s (a+ρ) := by
  have l := Rat.mul_le_mul_of_nonneg_left h.1 (Rat.le_of_lt hr)
  have u := Rat.mul_le_mul_of_nonneg_left h.2 (Rat.le_of_lt hr)
  have hd := Rat.div_mul_cancel (a := s.place) (b := r) (by grind)
  have eq : a + ρ = r*ρ := by grind
  have neg : -a-ρ = -(r*ρ) := by grind
  rw [eq, neg]
  dsimp [rootEdge]
  grind

/-- **Source:** Lemma 10.14.
**Statement:** A comparison table satisfying the accepted/rejected edge conditions chooses an
admissible digit of the square-root recurrence.
**Proof:** Use the common threshold selector and cancel the positive estimate scale.
**Formalization:** Error is measured in scaled estimate units, allowing an exact initial estimate. -/
theorem root_select_admissible (m : Nat → Int) (A : Int) (r ρ scale err : Rat)
    (s : State) (low : Int) (n : Nat) (hs : 0 < scale)
    (outerLo : rootEdge r s ((low : Rat)-ρ) ≤ r*s.remainder)
    (outerHi : r*s.remainder ≤ rootEdge r s ((low : Rat)+n+ρ))
    (onHit : ∀ i < n, m i ≤ A → (m i : Rat) - err ≤ scale*(r*s.remainder))
    (onMiss : ∀ i < n, ¬ m i ≤ A → scale*(r*s.remainder) ≤ (m i : Rat))
    (hitEdge : ∀ i < n, m i ≤ A →
      scale*rootEdge r s ((low : Rat)+i+1-ρ) + err ≤ (m i : Rat))
    (missEdge : ∀ i < n, ¬ m i ≤ A →
      (m i : Rat) ≤ scale*rootEdge r s ((low : Rat)+i+ρ)) :
    RootAdmissible r ρ s (low + (selectIndex m A n : Nat)) := by
  let L (i : Nat) := rootEdge r s ((low : Rat) + i - ρ)
  let U (i : Nat) := rootEdge r s ((low : Rat) + i + ρ)
  have h := selectIndex_bounds m A L U (r*s.remainder) n (by dsimp [L]; grind) outerHi
  have cancel {a b : Rat} (h : scale*a ≤ scale*b) : a ≤ b := by
    apply Decidable.byContradiction
    intro hn
    have hh : b < a := by grind
    have := Rat.mul_lt_mul_of_pos_left hh hs
    grind
  have hit : ∀ i < n, m i ≤ A → L (i+1) ≤ r*s.remainder := by
    intro i hi hx
    have a := onHit i hi hx
    have b := hitEdge i hi hx
    apply cancel
    suffices suff : (low : Rat) + ((i+1 : Nat) : Rat) = (low : Rat) + i + 1 by
      simpa only [L, suff] using
        (show scale*rootEdge r s ((low : Rat)+i+1-ρ) ≤ scale*(r*s.remainder) by grind)
    grind
  have miss : ∀ i < n, ¬m i ≤ A → r*s.remainder ≤ U i := by
    intro i hi hx
    have a := onMiss i hi hx
    have b := missEdge i hi hx
    apply cancel
    exact Rat.le_trans a b
  have final := h hit miss
  simpa [L, U, RootAdmissible, rootEdge, Rat.intCast_natCast] using final

/-- **Source:** Lemma 10.14, exact shifted remainder case.
**Statement:** Flooring an exact scaled remainder preserves each comparison to an integer threshold.
**Proof:** The integer floor property gives exactly the same ordering at integer cut points.
**Formalization:** Both directions have zero error at threshold boundaries. -/
theorem floor_hit_miss (W : Rat) (m : Int) :
    (m ≤ W.floor → (m : Rat) ≤ W) ∧ (¬m ≤ W.floor → W ≤ (m : Rat)) := by
  constructor
  · exact Rat.le_floor_iff.mp
  · intro h
    have hi := Rat.floor_lt_iff.mp (show W.floor < m by omega)
    exact Rat.le_of_lt hi

/-- **Source:** Eq. (10.15).
**Statement:** The emitted digit is within the finite range scanned by the comparator.
**Proof:** An accepted threshold returns its own index, and a rejected one uses an earlier index.
**Formalization:** The same bound holds even when the row contains equal thresholds. -/
theorem selectIndex_le (m : Nat → Int) (a : Int) (n : Nat) : selectIndex m a n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => unfold selectIndex; split <;> omega

end FormalArithmetic.SRT
