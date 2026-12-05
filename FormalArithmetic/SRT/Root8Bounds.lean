import FormalArithmetic.SRT.Root8

/-!
# Checking radix-8 square-root table edges

Why should a table row chosen after two digits still work many digits
later? The later partial roots stay close to the saved one. After the
second digit their distance from it is at most $(4/7)(1/64-u)$ for
current place $u$. Retaining the $u$ term matters at the exceptional
lower edge in row one. For a fixed digit both comparison edges are
affine in the partial root and its place, so checking the four corners
of the resulting strip suffices.

## Check the range described by a saved row

A saved row describes the anchor $Q_2$ and the partial roots that a
tail of signed digits can reach from it. At the next cycle the place
is $1/512$, so the biggest permitted change from the anchor is
$4/512=1/128$. The drift formula above gives exactly that amount
at $u=1/512$. The range also respects the endpoints $1/2$ and $1$.
The shrinking place and bounded drift constrain the admissible table
inputs together.

The first row is checked at the initialized $Q=1$ and $u=1$ with an
exact comparison. The second uses the possible values after one digit
at $u=1/8$. The first use of the stable table is checked at its anchor
with $u=1/64$. See `root8_initial_bound`, `root8_second_bound`, and
`root8_third_bound` for these stages of Lemma 10.16. For later cycles,
`root8_stable_bound` checks the range around each saved row and accepts
estimates within one integer unit on the scale-128 grid.
-/

namespace FormalArithmetic.SRT

private structure Strip where
  left : Rat
  right : Rat
  lo : Rat
  loSlope : Rat
  hi : Rat
  hiSlope : Rat

private def Strip.Contains (band : Strip) (s : State) : Prop :=
  band.left ≤ s.place ∧ s.place ≤ band.right ∧
  band.lo + band.loSlope*s.place ≤ s.value ∧ s.value ≤ band.hi + band.hiSlope*s.place

private def vertex (b : Strip) (right high : Bool) : State :=
  let u := if right then b.right else b.left
  let q := if high then b.hi+b.hiSlope*u else b.lo+b.loSlope*u
  ⟨q,u,0⟩

private def upperCert (b : Strip) (c g t : Rat) : Prop :=
  ∀ (right high : Bool), let s := vertex b right high
                         c*s.value+g*s.place ≤ t

private instance (b : Strip) (c g t : Rat) : Decidable (upperCert b c g t) :=
  inferInstanceAs (Decidable (∀ _ _ : Bool, _))

private theorem strip_bound (b : Strip) (c g t : Rat) (s : State)
    (h : b.Contains s) (cert : upperCert b c g t) : c*s.value + g*s.place ≤ t := by
  obtain ⟨hl, hr, hq, hQ⟩ := h
  have face (y v : Rat) (h0 : c*(y+v*b.left)+g*b.left ≤ t)
      (h1 : c*(y+v*b.right)+g*b.right ≤ t) : c*(y+v*s.place)+g*s.place ≤ t := by
    let a := c*v+g
    have hh := (linear_on_bin a b.left b.right s.place (min (a*b.left) (a*b.right)) (t-c*y)
      hl hr (by grind) (by grind) (by dsimp [a]; grind) (by dsimp [a]; grind)).2
    dsimp [a] at hh
    grind
  rcases (Rat.le_total : 0 ≤ c ∨ c ≤ 0) with hc | hc
  · have f := face b.hi b.hiSlope (cert false true) (cert true true)
    have := Rat.mul_le_mul_of_nonneg_left hQ hc
    grind
  · have f := face b.lo b.loSlope (cert false false) (cert true false)
    have := Rat.mul_le_mul_of_nonneg_left hq (show 0 ≤ -c by grind)
    grind

private def singletonStrip (q u : Rat) : Strip := ⟨u,u,q,0,q,0⟩

private def stableStrip (b : Fin 33) : Strip :=
  let q := root8Anchor b
  let t : Rat := 4/7
  ⟨0, 1/512,
   if b = 0 then 1/2 else q-t/64, if b = 0 then 0 else t,
   if b = 32 then 1 else q+t/64, if b = 32 then 0 else -t⟩

private def comparisonCert (band : Strip) (i : Fin 8) (m : Int) (margin : Rat) : Prop :=
  let z := (-4 : Rat) + (i.val : Rat) + 1 - 4/7
  let y := (-4 : Rat) + (i.val : Rat) + 4/7
  upperCert band (256*z) (16*z^2) (m-margin) ∧ upperCert band (-(256*y)) (-(16*y^2)) (-m)
private instance (band : Strip) (i : Fin 8) (m : Int) (margin : Rat) :
    Decidable (comparisonCert band i m margin) := inferInstanceAs (Decidable (_ ∧ _))

set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

private theorem first_cert : ∀ i : Fin 8,
    let m := root8Threshold 0 32 i
    let band := singletonStrip 1 1
    let z := (-4 : Rat) + (i.val : Rat) + 1 - 4/7
    let y := (-4 : Rat) + (i.val : Rat) + 4/7
    (i.val < 4 → upperCert band (256*z) (16*z^2) m) ∧
    upperCert band (-(256*y)) (-(16*y^2)) (-m) := by decide +kernel

private theorem second_cert : ∀ b : Fin 33, ∀ i : Fin 8, b.val % 8 = 0 →
    comparisonCert (singletonStrip (root8Anchor b) (1/8)) i (root8Threshold 1 b i) 1 := by
  decide +kernel

private theorem third_cert : ∀ b : Fin 33, ∀ i : Fin 8,
    comparisonCert (singletonStrip (root8Anchor b) (1/64)) i (root8Threshold 2 b i) 1 := by
  decide +kernel

private theorem stable_cert : ∀ b : Fin 33, ∀ i : Fin 8,
    comparisonCert (stableStrip b) i (root8Threshold 2 b i) 1 := by decide +kernel

private theorem cert_hit (band : Strip) (s : State) (bc : band.Contains s)
    (i : Fin 8) (m : Int) (margin : Rat)
    (h : let z := (-4 : Rat) + (i.val : Rat) + 1 - 4/7
         upperCert band (256*z) (16*z^2) (m-margin)) :
    128*rootEdge 8 s ((-4 : Rat) + i.val + 1 - 4/7) + margin ≤ (m : Rat) := by
  have hh := strip_bound _ _ _ _ _ bc h
  dsimp [rootEdge]
  grind

private theorem cert_miss (band : Strip) (s : State) (bc : band.Contains s)
    (i : Fin 8) (m : Int)
    (h : let y := (-4 : Rat) + (i.val : Rat) + 4/7
         upperCert band (-(256*y)) (-(16*y^2)) (-m)) :
    (m : Rat) ≤ 128*rootEdge 8 s ((-4 : Rat) + i.val + 4/7) := by
  have hh := strip_bound _ _ _ _ _ bc h
  dsimp [rootEdge]
  grind

private theorem root8_compare (s : State) (A : Int) (m : Nat → Int) (err : Rat)
    (h : RootBound (4/7) s)
    (onHit : ∀ i < 8, m i ≤ A → (m i : Rat) - err ≤ 128*(8*s.remainder))
    (onMiss : ∀ i < 8, ¬m i ≤ A → 128*(8*s.remainder) ≤ (m i : Rat))
    (hitEdge : ∀ i < 8, m i ≤ A →
      128*rootEdge 8 s ((-4 : Rat)+i+1-4/7) + err ≤ (m i : Rat))
    (missEdge : ∀ i < 8, ¬m i ≤ A →
      (m i : Rat) ≤ 128*rootEdge 8 s ((-4 : Rat)+i+4/7)) :
    RootBound (4/7) (rootStep 8 s (-4 + (selectIndex m A 8 : Nat))) := by
  apply rootStep_bound
  obtain ⟨l,u⟩ := root_outer_edges 8 (4/7) 4 s (by decide +kernel) (by decide +kernel) h
  apply root_select_admissible m A 8 (4/7) 128 err s (-4) 8 (by decide +kernel)
  · exact l
  · rw [show ((-4 : Int) : Rat) + ((8 : Nat) : Rat) + 4/7 = 4+4/7 by decide +kernel]; exact u
  · exact onHit
  · exact onMiss
  · exact hitEdge
  · exact missEdge

private theorem certified_step (s : State) (stage : Nat) (b : Fin 33) (band : Strip)
    (bc : band.Contains s) (cert : ∀ i : Fin 8, comparisonCert band i (root8Threshold stage b i) 1)
    (A : Int) (lo : (A : Rat)-1 ≤ 128*(8*s.remainder))
    (hi : 128*(8*s.remainder) ≤ (A : Rat)+1) (h : RootBound (4/7) s) :
    RootBound (4/7) (rootStep 8 s (root8Digit stage b A)) := by
  apply root8_compare s A (root8Threshold stage b) 1 h
  · intro i _; exact (estimate_comparisons A _ _ lo hi).1
  · intro i _; exact (estimate_comparisons A _ _ lo hi).2
  · intro i ih _; exact cert_hit band s bc ⟨i,ih⟩ _ 1 (cert ⟨i,ih⟩).1
  · intro i ih _; exact cert_miss band s bc ⟨i,ih⟩ _ (cert ⟨i,ih⟩).2

/-- **Source:** Figure 10.5 and Lemma 10.16.
**Statement:** On the first root step the initial row preserves both residual bounds.
**Proof:** Positive digits cannot be selected from a negative initial remainder.
Check each reachable threshold at the known unit place and root.
**Formalization:** Use the exact scaled comparison at initialization. -/
theorem root8_initial_bound (x : Rat) (xl : 1/4 ≤ x) (xh : x < 1) :
    RootBound (4/7) (root8 x 1) := by
  let s := rootInit x
  let W := 128*(8*s.remainder)
  let m := root8Threshold 0 32
  change RootBound _ (rootStep 8 s (root8Digit 0 32 W.floor))
  have bc : (singletonStrip 1 1).Contains s := by dsimp [Strip.Contains, singletonStrip, s, rootInit]; grind
  have bound : RootBound (4/7) s := by dsimp [RootBound,s,rootInit]; grind
  apply root8_compare s W.floor m 0 bound
  · intro i _ h; have hh := (floor_hit_miss W (m i)).1 h; grind
  · intro i _ h; exact (floor_hit_miss W (m i)).2 h
  · intro i hi hit
    have zero : ∀ i : Fin 8, 4 ≤ i.val → m i = 0 := by decide +kernel
    have small : i < 4 := by
      apply Decidable.byContradiction
      intro hn
      have hz := zero ⟨i,hi⟩ (by change 4 ≤ i; omega)
      have hW := (floor_hit_miss W _).1 hit
      change (m i : Rat) ≤ 128*(8*(x-1)) at hW
      change m i = 0 at hz
      rw [hz] at hW
      grind
    have hc := (first_cert ⟨i,hi⟩).1 small
    apply cert_hit _ s bc ⟨i,hi⟩ _ 0
    rw [show (m i : Rat) - 0 = m i by grind]; exact hc
  · intro i hi _; exact cert_miss _ s bc ⟨i,hi⟩ _ (first_cert ⟨i,hi⟩).2

/-- **Source:** Figure 10.6 and Lemma 10.16.
**Statement:** The second comparison works for each of the five reachable rows and every
accurate scaled estimate.
**Proof:** Verify the four corner inequalities of the singleton state for each row.
**Formalization:** The finite row index is a multiple of eight. -/
theorem root8_second_bound (s : State) (b : Fin 33) (hb : b.val % 8 = 0)
    (hq : s.value = root8Anchor b) (hu : s.place = 1/8) (A : Int)
    (lo : (A : Rat)-1 ≤ 128*(8*s.remainder)) (hi : 128*(8*s.remainder) ≤ (A : Rat)+1)
    (h : RootBound (4/7) s) : RootBound (4/7) (rootStep 8 s (root8Digit 1 b A)) := by
  apply certified_step s 1 b (singletonStrip (root8Anchor b) (1/8)) _ (fun i => second_cert b i hb) A lo hi h
  dsimp [Strip.Contains,singletonStrip]
  grind

/-- **Source:** Figure 10.7 and Lemma 10.16.
**Statement:** Once two digits are available the stable table works at the exact anchor and place.
**Proof:** Check each threshold at the anchor.
**Formalization:** This is the transition into the stable digit loop. -/
theorem root8_third_bound (s : State) (b : Fin 33) (hq : s.value = root8Anchor b)
    (hu : s.place = 1/64) (A : Int) (lo : (A : Rat)-1 ≤ 128*(8*s.remainder))
    (hi : 128*(8*s.remainder) ≤ (A : Rat)+1) (h : RootBound (4/7) s) :
    RootBound (4/7) (rootStep 8 s (root8Digit 2 b A)) := by
  apply certified_step s 2 b (singletonStrip (root8Anchor b) (1/64)) _ (third_cert b) A lo hi h
  dsimp [Strip.Contains,singletonStrip]
  grind

/-- **Source:** Figure 10.7 and Lemma 10.16.
**Statement:** Every later comparison preserves the residual bounds throughout the reachable
anchor strip, for all 33 rows and all eight finite thresholds, including the row-one exception.
**Proof:** Each edge is affine in both root and place. Check the four vertices of the reachable
strip and interpolate twice. Keep the place term when bounding drift from the anchor.
**Formalization:** Use the scale-128 two-sided estimate model and the root range $[1/2,1]$. -/
theorem root8_stable_bound (s : State) (b : Fin 33) (u0 : 0 ≤ s.place) (u1 : s.place ≤ 1/512)
    (q0 : 1/2 ≤ s.value) (q1 : s.value ≤ 1)
    (tailLo : root8Anchor b - (4/7)*(1/64 - s.place) ≤ s.value)
    (tailHi : s.value ≤ root8Anchor b + (4/7)*(1/64 - s.place))
    (A : Int) (lo : (A : Rat)-1 ≤ 128*(8*s.remainder))
    (hi : 128*(8*s.remainder) ≤ (A : Rat)+1) (h : RootBound (4/7) s) :
    RootBound (4/7) (rootStep 8 s (root8Digit 2 b A)) := by
  apply certified_step s 2 b (stableStrip b) _ (stable_cert b) A lo hi h
  dsimp [Strip.Contains,stableStrip]
  refine ⟨u0,u1,?_,?_⟩
  · split <;> grind
  · split <;> grind

end FormalArithmetic.SRT
