import FormalArithmetic.Float.Normalization

/-!
# Where a faithful quotient lies

Near a power of two, the gap between adjacent quotients changes by a
factor of two. A proof that the subtraction $a-bq$ is representable
must establish which grid contains $q$. Two distinct $p$-exact
operands between one and two differ by at least $2^{1-p}$. This keeps
a faithful quotient on the proper side of the power-of-two boundary
and determines the units for the residual.

## Why the sign of the quotient exponent matters

When $a>b$, the quotient lies in $[1,2)$ and its last-bit spacing at
precision $p$ is $2^{1-p}$. When $a<b$, the quotient lies in $[1/2,1)$,
where the spacing is half as large. The boundary at 1 therefore
cannot be treated as a point on a uniform grid with the same spacing
on both sides. If $a=b$, the true quotient is 1 and the hypothesis
forces the preliminary quotient to be 1 as well.

At precision four, take $a=3/2$, $b=5/4$, and $q=9/8$. The quotient
grid has spacing $1/8$, and $|6/5-9/8|=3/40$ is below that spacing.
Although $bq=45/32$ needs more than four significant bits, the
subtraction $a-bq=3/32$ has only two significant bits. Computing
the subtraction in an FMA keeps this exact residual available.

`correction_binades` locates the true and preliminary quotients.
`correction_residual_exact` gives the representability result.
Both support the hypotheses used in Russinoff §11.2, Lemma 11.3.
-/

namespace FormalArithmetic.Div
open FormalArithmetic.Float

private theorem abs_range {x b : Rat} (h : x.abs < b) : -b < x ∧ x < b := by
  by_cases hz : 0 ≤ x
  · rw [Rat.abs_of_nonneg hz] at h; grind
  · rw [Rat.abs_of_nonpos (by grind)] at h; grind

private theorem norm_exp {x : Rat} (lo : 1 ≤ x) (hi : x < 2) : binaryExponent x = 0 := by
  apply exponent_of_interval (by grind)
  · exact (show binaryScale 0 = 1 by decide +kernel) ▸ lo
  · exact (show binaryScale (0+1) = 2 by decide +kernel) ▸ hi

private theorem half_exp {x : Rat} (lo : 1/2 ≤ x) (hi : x < 1) : binaryExponent x = -1 := by
  apply exponent_of_interval (by grind)
  · exact (show binaryScale (-1) = 1/2 by decide +kernel) ▸ lo
  · exact (show binaryScale (-1+1) = 1 by decide +kernel) ▸ hi

private theorem digit_ulp (p : Nat) : binaryScale (1-(p : Int)) = 2*binaryScale (-(p : Int)) := by
  rw [Int.sub_eq_add_neg,binaryScale_add]
  rfl

private theorem below_half (p : Nat) : binaryScale (-(p : Int)-1) = binaryScale (-(p : Int))/2 := by
  rw [Int.sub_eq_add_neg,binaryScale_add]
  rfl

private theorem exact_one (p : Nat) (hp : 1 < p) : precisionExact 1 p :=
  precisionExact_mono 1 (by omega : 1 ≤ p) (by decide +kernel)
private theorem exact_half (p : Nat) (hp : 1 < p) : precisionExact (1/2) p :=
  precisionExact_mono (1/2) (by omega : 1 ≤ p) (by decide +kernel)
private theorem exact_two (p : Nat) (hp : 1 < p) : precisionExact 2 p :=
  precisionExact_mono 2 (by omega : 1 ≤ p) (by decide +kernel)

private theorem upper_norm (p : Nat) (hp : 1 < p) {x : Rat} (lo : 1 ≤ x) (hi : x < 2)
    (ex : precisionExact x p) : x + 2*binaryScale (-(p : Int)) ≤ 2 := by
  have h := nextPositive_le x 2 p (by grind) hi ex (exact_two p hp)
  simpa [nextPositive,unitExponent,norm_exp lo hi, digit_ulp] using h

private theorem norm_gap (p : Nat) {a b : Rat} (lo : 1 ≤ a) (hi : a < 2) (lt : a < b)
    (ea : precisionExact a p) (eb : precisionExact b p) : a+2*binaryScale (-(p : Int)) ≤ b := by
  have h := nextPositive_le a b p (by grind) lt ea eb
  simpa [nextPositive,unitExponent,norm_exp lo hi, digit_ulp] using h

private theorem predecessor_one (p : Nat) : previousPositive 1 p = 1-binaryScale (-(p : Int)) := by
  have E : binaryExponent 1 = 0 := by decide +kernel
  have S : binaryScale 0 = 1 := by decide +kernel
  simp only [previousPositive,E,S,ite_true,unitExponent]
  congr 2
  omega

private theorem predecessor_half (p : Nat) :
    previousPositive (1/2) p = 1/2 - binaryScale (-(p : Int))/2 := by
  have E : binaryExponent (1/2) = -1 := by decide +kernel
  have S : binaryScale (-1) = 1/2 := by decide +kernel
  simp only [previousPositive,E,S,ite_true,unitExponent]
  rw [← below_half]
  congr 2
  omega

private theorem successor_one (p : Nat) : nextPositive 1 p = 1+2*binaryScale (-(p : Int)) := by
  have E : binaryExponent 1 = 0 := by decide +kernel
  simp [nextPositive,unitExponent,E,digit_ulp]

/-- **Source:** Chapter 11, §11.2, Lemma 11.3.
**Statement:** With distinct normalized exact operands, a faithful exact quotient has the same binary exponent as the true quotient. Equal operands force its value to one.
**Proof:** Use the grid gap between operands to bound the quotient, then rule out the adjacent exact value across one or one half.
**Formalization:** The candidate and exact quotient are rational and the exponent is zero or minus one. -/
theorem correction_binades (p : Nat) (hp : 1 < p) (a b q : Rat)
    (a0 : 1 ≤ a) (a1 : a < 2) (b0 : 1 ≤ b) (b1 : b < 2)
    (ea : precisionExact a p) (eb : precisionExact b p) (eq : precisionExact q p)
    (faithful : (a/b-q).abs < binaryScale ((if b < a then 0 else -1 : Int)+1-p)) :
    (a = b ∧ q = 1) ∨
    (binaryExponent (a/b) = (if b < a then 0 else -1 : Int) ∧
      binaryExponent q = (if b < a then 0 else -1 : Int)) := by
  let h := binaryScale (-(p : Int))
  have hpos : 0 < h := binaryScale_pos _
  have hmax : h ≤ 1/4 := by
    have hh := binaryScale_le (-(p : Int)) (-2) (by omega)
    rwa [show binaryScale (-2) = 1/4 by decide +kernel] at hh
  have bp : 0 < b := by grind
  have first : 1/2 < a/b := (Rat.lt_div_iff bp).mpr (by grind)
  have last : a/b < 2 := (Rat.div_lt_iff bp).mpr (by grind)
  have hb := Rat.mul_lt_mul_of_pos_right b1 hpos
  by_cases ba : b < a
  · simp only [ba,ite_true,Int.zero_add,digit_ulp] at faithful ⊢
    obtain ⟨lo,hi⟩ := abs_range faithful
    change -(2*h) < _ at lo
    change _ < 2*h at hi
    have bGap := norm_gap p b0 b1 ba eb ea
    change b+2*h ≤ a at bGap
    have aU := upper_norm p hp a0 a1 ea
    change a+2*h ≤ 2 at aU
    have divlo : 1+h < a/b := (Rat.lt_div_iff bp).mpr (by grind)
    have divhi : a/b ≤ 2-2*h := by
      apply Rat.le_of_mul_le_mul_right (c := b) _ bp
      rw [Rat.div_mul_cancel (Rat.ne_of_gt bp)]
      have := Rat.mul_le_mul_of_nonneg_left b0 (show 0 ≤ 2-2*h by grind)
      grind
    have qp : 0 < q := by grind
    have qlo : 1 ≤ q := by
      by_cases lt : q < 1
      · have g := le_previousPositive 1 q p qp lt (by omega) (exact_one p hp) eq
        rw [predecessor_one] at g
        change q ≤ 1-h at g
        grind
      · exact Rat.not_lt.mp lt
    exact Or.inr ⟨norm_exp (by grind) last, norm_exp qlo (by grind)⟩
  · simp only [ba,ite_false,show (-1 : Int)+1=0 from rfl,Int.zero_sub] at faithful ⊢
    obtain ⟨lo,hi⟩ := abs_range faithful
    change -h < _ at lo
    change _ < h at hi
    have qp : 0 < q := by grind
    by_cases same : a = b
    · have one : a/b = 1 := by rw [same,Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt bp)]
      have qlo : 1 ≤ q := by
        by_cases lt : q < 1
        · have g := le_previousPositive 1 q p qp lt (by omega) (exact_one p hp) eq
          rw [predecessor_one] at g
          change q ≤ 1-h at g
          grind
        · exact Rat.not_lt.mp lt
      have qhi : q ≤ 1 := by
        by_cases gt : 1 < q
        · have g := nextPositive_le 1 q p (by decide) gt (exact_one p hp) eq
          rw [successor_one] at g
          change 1+2*h ≤ q at g
          grind
        · exact Rat.not_lt.mp gt
      exact Or.inl ⟨same,Rat.le_antisymm qhi qlo⟩
    · have ab : a < b := by grind
      have aGap := norm_gap p a0 a1 ab ea eb
      change a+2*h ≤ b at aGap
      have bU := upper_norm p hp b0 b1 eb
      change b+2*h ≤ 2 at bU
      have dLo : 1/2+h/2 < a/b := (Rat.lt_div_iff bp).mpr (by grind)
      have dHi : a/b < 1-h := (Rat.div_lt_iff bp).mpr (by grind)
      have qlo : 1/2 ≤ q := by
        by_cases lt : q < 1/2
        · have g := le_previousPositive (1/2) q p qp lt (by omega) (exact_half p hp) eq
          rw [predecessor_half] at g
          change q ≤ 1/2-h/2 at g
          grind
        · exact Rat.not_lt.mp lt
      exact Or.inr ⟨half_exp (by grind) (by grind), half_exp qlo (by grind)⟩

private def Grid (x : Rat) (g : Int) : Prop := ∃ z : Int, x = (z : Rat)*binaryScale g

private theorem refine_grid {x : Rat} {g f : Int} (hg : Grid x g) (h : f ≤ g) :
    Grid x f := by
  obtain ⟨z,hz⟩ := hg
  let n := (g-f).toNat
  have n_eq : g = (n : Int)+f := by dsimp [n]; omega
  have scaleN : binaryScale n = ((2^n : Nat) : Rat) := by simp [binaryScale,Rat.zpow_natCast]
  refine ⟨z*(2^n : Nat), ?_⟩
  rw [hz,n_eq,binaryScale_add,scaleN,Rat.intCast_mul,Rat.intCast_natCast,Rat.mul_assoc]

private theorem exact_zero (p : Nat) : precisionExact 0 p :=
  (precisionExact_iff_grid ..).mpr ⟨0, by simp⟩

/-- **Source:** Chapter 11, §11.2, Lemma 11.3.
**Statement:** The exact residual of a faithful p-exact quotient is itself p-exact.
**Proof:** The product and difference are integer multiples of the product grid. Faithful error bounds force that grid to be at least as coarse as the residual's p-bit grid.
**Formalization:** Handle exact cancellation separately and bound the residual exponent for either sign. -/
theorem correction_residual_exact (p : Nat) (hp : 1 < p) (a b q : Rat)
    (a0 : 1 ≤ a) (a1 : a < 2) (b0 : 1 ≤ b) (b1 : b < 2)
    (ea : precisionExact a p) (eb : precisionExact b p) (eq : precisionExact q p)
    (faithful : (a/b-q).abs < binaryScale ((if b < a then 0 else -1 : Int)+1-p)) :
    precisionExact (a-b*q) p := by
  let e : Int := if b < a then 0 else -1
  let u : Int := e+1-p
  let s : Int := 1-(p : Int)
  let r := a-b*q
  by_cases zero : r = 0
  · change precisionExact r p
    rw [zero]
    exact exact_zero p
  obtain same | ⟨_,exQ⟩ := correction_binades p hp a b q a0 a1 b0 b1 ea eb eq faithful
  · have : r = 0 := by dsimp [r]; rw [same.1,same.2]; grind
    contradiction
  change binaryExponent q = e at exQ
  have ec : e = 0 ∨ e = -1 := by dsimp [e]; split <;> simp
  have bp : 0 < b := by grind
  have unit := binaryScale_pos u
  obtain ⟨el,eh⟩ := abs_range faithful
  change -binaryScale u < _ at el
  change _ < binaryScale u at eh
  have ll := Rat.mul_lt_mul_of_pos_right el bp
  have hh := Rat.mul_lt_mul_of_pos_right eh bp
  have two := Rat.mul_lt_mul_of_pos_right b1 unit
  have can := Rat.div_mul_cancel (a := a) (Rat.ne_of_gt bp)
  have upper : r.abs < binaryScale (u+1) := by
    rw [binaryScale_add,show binaryScale 1 = 2 by decide +kernel, Rat.abs]
    dsimp [r]
    split <;> grind
  have er := (binaryExponent_bounds r zero).1
  have step : binaryExponent r ≤ u := by
    by_cases h : u < binaryExponent r
    · have := binaryScale_le (u+1) (binaryExponent r) (by omega)
      grind
    · omega
  have ga := (precisionExact_iff_grid a p).mp ea
  have gb := (precisionExact_iff_grid b p).mp eb
  have gq := (precisionExact_iff_grid q p).mp eq
  simp only [unitExponent,norm_exp a0 a1,norm_exp b0 b1,Int.zero_add,exQ] at ga gb gq
  change Grid a s at ga
  change Grid b s at gb
  change Grid q u at gq
  obtain ⟨B,hB⟩ := gb
  obtain ⟨Q,hQ⟩ := gq
  have hu : u ≤ 0 := by dsimp [u]; omega
  obtain ⟨A,hA⟩ := refine_grid ga (show s+u ≤ s by omega)
  have prod : b*q = ((B*Q : Int) : Rat)*binaryScale (s+u) := by
    rw [hB,hQ,binaryScale_add,Rat.intCast_mul]
    grind
  have residual : Grid r (s+u) := by
    refine ⟨A-B*Q, ?_⟩
    dsimp [r]
    rw [prod,hA,Rat.intCast_sub]
    grind
  apply (precisionExact_iff_grid r p).mpr
  apply refine_grid residual
  dsimp [unitExponent,s]
  omega

end FormalArithmetic.Div
