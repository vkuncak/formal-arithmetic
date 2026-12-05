import FormalArithmetic.Div.FMA

/-!
# The final quotient correction

The final correction may still differ from the exact quotient. It is
enough to show that the two values meet every rounding boundary in
the same way. In units of the quotient’s last place, let $Q$ be its
current integer index and $B<2^p$ the normalized denominator’s
integer significand. The true quotient index is $Q+E/B$ with integer
$|E|<B$. A reciprocal of relative error below $2^{-p}$ changes $E$ to
$Ef$ with $|f-1|<2^{-p}$. The integer distances from the next endpoint
and from the midpoint control the rounding decision.

## A rounding threshold is easier to protect than a value

For a quotient written in units of its last place, an integer cut
separates adjacent directed-rounding choices and a half-integer cut
separates nearest-rounding choices. The corrected quotient may be
slightly different from the ideal quotient. A shared set of threshold
comparisons is enough to choose the same rounded value.

For the four-bit example with $a=3/2$, $b=5/4$, and $q=9/8$, the
quotient index is $9+6/10$ and the nearest cut is $9+1/2$. Taking
$y=13/16$ perturbs the fractional offset by a factor of $by=65/64$,
so it becomes $39/64$. Both offsets remain above the half-way cut
and below the next integer. Either value rounds to $10/8$ under
nearest-even, and either value rounds to $9/8$ toward zero. The
proof uses integer separation to certify this kind of comparison
for any eligible denominator and faithful preliminary quotient.

`correction_preserves_cuts` is the local transfer argument.
`correction_on_grid` applies it to the rounding rules, and
`finalCorrection_same_binade` accounts for the binade boundaries
when applying Russinoff §11.2, Lemma 11.3.
-/

namespace FormalArithmetic.Div
open FormalArithmetic.Float

private theorem cast_le {a b : Int} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := Rat.intCast_le_intCast.mpr h
private theorem cast_lt {a b : Int} (h : a < b) : (a : Rat) < (b : Rat) := Rat.intCast_lt_intCast.mpr h

private theorem abs_upper {x b : Rat} (h : x.abs < b) : -b < x ∧ x < b := by
  by_cases h0 : 0 ≤ x
  · rw [Rat.abs_of_nonneg h0] at h; grind
  · rw [Rat.abs_of_nonpos (by grind)] at h; grind

private theorem positive_offset (E B T : Int) (f : Rat) (e0 : 0 < E)
    (eB : E < B) (bT : B < T) (fl : (T : Rat)-1 < f*T) (fh : f*T < (T : Rat)+1) :
    0 < E*f ∧ E*f < B ∧
    (2*E < B → 2*E*f < B) ∧ (B < 2*E → (B : Rat) < 2*E*f) := by
  have ep := cast_lt e0
  have el := cast_le (show E+1 ≤ B by omega)
  have t0 := cast_lt (show 0 < T by omega)
  have t1 := cast_le (show 2 ≤ T by omega)
  have bt := cast_lt bT
  simp only [Rat.intCast_add, Rat.intCast_one] at el
  have l := Rat.mul_lt_mul_of_pos_left fl ep
  have h := Rat.mul_lt_mul_of_pos_left fh ep
  have pos : 0 < f := by
    by_cases hn : 0 < f
    · exact hn
    · have neg := Rat.mul_le_mul_of_nonneg_right (show f ≤ 0 by grind) (Rat.le_of_lt t0)
      grind
  have upper (z : Rat) (mz : z*f*T < z*(T+1)) (gap : z+1 ≤ (B : Rat)) :
      z*f < B := by
    have prod := Rat.mul_le_mul_of_nonneg_right gap (Rat.le_of_lt t0)
    exact Rat.lt_of_mul_lt_mul_right (c := (T : Rat)) (by grind) (Rat.le_of_lt t0)
  refine ⟨Rat.mul_pos ep pos, upper E (by grind) el, ?_, ?_⟩
  · intro gap
    have g := cast_le (show 2*E+1 ≤ B by omega)
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_one] at g
    exact upper (2*E) (by grind) (by grind)
  · intro gap
    have g := cast_le (show B+1 ≤ 2*E by omega)
    have gd := cast_le (show B+1 ≤ T by omega)
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_one] at g gd
    have factors : 0 ≤ (T : Rat)-1 := by grind
    have prod := Rat.mul_le_mul_of_nonneg_right g factors
    exact Rat.lt_of_mul_lt_mul_right (c := (T : Rat)) (by grind) (Rat.le_of_lt t0)

/-- **Source:** Russinoff, §11.2, Lemma 11.3, Eqs. (11.2)–(11.4).
**Statement:** The corrected candidate preserves every strict half-grid comparison of the true
quotient if the current integer residual is less than one divisor in magnitude.
**Proof:** For a positive residual use the integer endpoint and midpoint margins. For a negative
residual negate both offsets. All more distant half-grid points are beyond one place.
**Formalization:** This local form uses integer significands and the factor $f=by$. -/
theorem correction_preserves_cuts (E B T : Int) (f : Rat)
    (b0 : 0 < B) (bT : B < T) (el : -B < E) (eh : E < B)
    (fl : (T : Rat)-1 < f*T) (fh : f*T < (T : Rat)+1) (k : Int) :
    (2*E < k*B → 2*(E : Rat)*f < (k : Rat)*B) ∧
    (k*B < 2*E → (k : Rat)*B < 2*(E : Rat)*f) := by
  have bp := cast_lt b0
  have symmetric (D : Int) (dl : 0 < D) (dh : D < B) (k : Int) :
      (2*D < k*B → 2*(D : Rat)*f < (k : Rat)*B) ∧
      (k*B < 2*D → (k : Rat)*B < 2*(D : Rat)*f) := by
    obtain ⟨pos,bound,lower,upper⟩ := positive_offset D B T f dl dh bT fl fh
    by_cases nonpos : k ≤ 0
    · have hk := cast_le nonpos
      have ki := Int.mul_nonpos_of_nonpos_of_nonneg nonpos (by omega : 0 ≤ B)
      have kr := Rat.mul_le_mul_of_nonneg_right hk (Rat.le_of_lt bp)
      exact ⟨fun h => False.elim (by omega), fun _ => by grind⟩
    by_cases one : k = 1
    · subst k; simpa using And.intro lower upper
    have hk := cast_le (show 2 ≤ k by omega)
    have ki := Int.mul_le_mul_of_nonneg_right (show 2 ≤ k by omega) (show 0 ≤ B by omega)
    have kr := Rat.mul_le_mul_of_nonneg_right hk (Rat.le_of_lt bp)
    exact ⟨fun _ => by grind, fun h => False.elim (by omega)⟩
  by_cases pos : 0 < E
  · exact symmetric E pos eh k
  by_cases zero : E = 0
  · subst E
    constructor <;> intro hx <;>
      have hc := cast_lt hx <;> simp only [Rat.intCast_mul] at hc <;> grind
  have s := symmetric (-E) (by omega) (by omega) (-k)
  constructor
  · intro h
    have hh : (-k)*B < 2*(-E) := by rw [Int.neg_mul]; omega
    have := s.2 hh
    simp only [Rat.intCast_neg] at this; grind
  · intro h
    have hh : 2*(-E) < (-k)*B := by rw [Int.neg_mul]; omega
    have := s.1 hh
    simp only [Rat.intCast_neg] at this; grind

private theorem no_midpoint_multiple (p : Nat) (B J : Int) (hp : 0 < B) (hb : B < 2^p) :
    ¬ (2^p : Int) ∣ (1+J*2)*B := by
  intro h
  have h2 : Int.gcd 2 (1+J*2) = 1 := by simp
  have hg := Int.gcd_pow_left_of_gcd_eq_one (k := p) h2
  have dvd := Int.dvd_gcd_mul_iff_dvd_mul.mpr h
  rw [hg] at dvd
  have hd : (2^p : Int) ∣ B := by simpa using dvd
  have := Int.le_of_dvd hp hd
  omega

private theorem floor_unique (v : Rat) (i : Int) (lo : (i : Rat) ≤ v) (hi : v < (i : Rat)+1) :
    v.floor = i := by
  have l := Rat.le_floor_iff.mpr lo
  have h := (Rat.floor_lt_iff (x := i+1)).mpr (by simpa only [Rat.intCast_add, Rat.intCast_one] using hi)
  omega

private theorem roundGrid_same_cuts (mode : RoundingMode) (u x z : Rat)
    (hx : 0 < x) (hz : 0 < z)
    (cuts : ∀ k : Int, (2*(x/u) < (k : Rat) → 2*(z/u) < (k : Rat)) ∧
                       ((k : Rat) < 2*(x/u) → (k : Rat) < 2*(z/u)))
    (off : ∀ k : Int, 2*(x/u) ≠ (k : Rat)) :
    roundGrid mode u z = roundGrid mode u x := by
  let v := x/u
  let w := z/u
  let i := v.floor
  have lo := Rat.floor_le v
  have hi := Rat.lt_floor_add_one v
  change (i : Rat) ≤ v at lo
  change v < ((i + 1 : Int) : Rat) at hi
  simp only [Rat.intCast_add, Rat.intCast_one] at hi
  have h0 := off (2*i)
  have h1 := off (2*i+1)
  have c0 := (cuts (2*i)).2
  have c1 := cuts (2*i+1)
  have c2 := (cuts (2*i+2)).1
  change 2*v ≠ _ at h0 h1
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_one] at h0 h1 c0 c1 c2
  have vlo : (i : Rat) < v := by grind
  have wlo : (i : Rat) < w := by
    have h := c0 (by change _ < 2*v; grind)
    change _ < 2*w at h; grind
  have whi : w < (i : Rat)+1 := by
    have h := c2 (by change 2*v < _; grind)
    change 2*w < _ at h; grind
  have wi := floor_unique w i (Rat.le_of_lt wlo) whi
  have eqGuard : guardSticky (w-i) = guardSticky (v-i) := by
    by_cases less : v-i < 1/2
    · have h := c1.1 (by change 2*v < _; grind)
      change 2*w < _ at h
      have a : ¬ (1/2 : Rat) ≤ w-i := by grind
      have b : ¬ (1/2 : Rat) ≤ v-i := by grind
      have c : w-i ≠ 0 := by grind
      have d : v-i ≠ 0 := by grind
      simp [guardSticky,a,b,c,d]
    · have h := c1.2 (by change _ < 2*v; grind)
      change _ < 2*w at h
      have a : (1/2 : Rat) ≤ w-i := by grind
      have b : (1/2 : Rat) ≤ v-i := by grind
      have c : w-i ≠ 1/2 := by grind
      have d : v-i ≠ 1/2 := by grind
      simp [guardSticky,a,b,c,d]
  have xn : ¬ x < 0 := by grind
  have zn : ¬ z < 0 := by grind
  simp only [roundGrid, xn, zn, decide_false, Bool.false_eq_true, ite_false]
  change (let g := guardSticky (w-w.floor); _) = _
  simp only [show (z/u).floor = (x/u).floor from wi]
  rw [show guardSticky (z/u - (x/u).floor) = guardSticky (x/u - (x/u).floor) from eqGuard]

private def Cuts (u x z : Rat) : Prop := ∀ k : Int,
  (2*(x/u) < (k : Rat) → 2*(z/u) < (k : Rat)) ∧ ((k : Rat) < 2*(x/u) → (k : Rat) < 2*(z/u))

private def Off (u x : Rat) : Prop := ∀ k : Int, 2*(x/u) ≠ (k : Rat)

private theorem transfer (p : Nat) (B N Q : Int) (u x z f : Rat)
    (hu : 0 < u) (b0 : 0 < B) (bT : B < 2^p)
    (dividend : (2^p : Int) ∣ 2*N) (lo : -B < N-B*Q) (hi : N-B*Q < B)
    (fl : ((2^p : Int) : Rat)-1 < f*((2^p : Int) : Rat))
    (fh : f*((2^p : Int) : Rat) < ((2^p : Int) : Rat)+1)
    (exactIdx : (x/u)*B = (N : Rat)) (corrected : (z/u)*B = (Q : Rat)*B + (N-B*Q : Int)*f) :
    z = x ∨ (Cuts u x z ∧ Off u x) := by
  by_cases eq : N-B*Q = 0
  · have nr := congrArg (fun i : Int => (i : Rat)) eq
    simp only [Rat.intCast_mul, Rat.intCast_sub] at nr
    rw [eq] at corrected
    have cancel := Rat.div_mul_cancel (a := x) (Rat.ne_of_gt hu)
    have cancel' := Rat.div_mul_cancel (a := z) (Rat.ne_of_gt hu)
    have bp := cast_lt b0
    have e : (z/u)*B = (x/u)*B := by grind
    have same : z/u = x/u := by
      exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (show z/u*B ≤ x/u*B by rw [e]; exact Rat.le_refl) bp)
        (Rat.le_of_mul_le_mul_right (show x/u*B ≤ z/u*B by rw [e]; exact Rat.le_refl) bp)
    rw [same] at cancel'
    exact Or.inl (by grind)
  · let E := N-B*Q
    have bp : (0 : Rat) < B := cast_lt b0
    right; constructor
    · intro k
      have cc := correction_preserves_cuts E B (2^p) f b0 bT lo hi fl fh (k-2*Q)
      have intEq : ((k-2*Q : Int) : Rat) = (k : Rat)-2*(Q : Rat) := by simp
      have ee : (E : Rat) = (N : Rat)-(B : Rat)*(Q : Rat) := by simp [E]
      constructor
      · intro h
        have mul := Rat.mul_lt_mul_of_pos_right h bp
        have cmp : 2*E < (k-2*Q)*B := by
          apply Rat.intCast_lt_intCast.mp
          simp only [Rat.intCast_mul,intEq,ee]; grind
        have res := cc.1 cmp
        rw [intEq] at res
        change (z/u)*B = (Q : Rat)*B + (E : Rat)*f at corrected
        apply Rat.lt_of_mul_lt_mul_right (c := (B : Rat)) _ (Rat.le_of_lt bp)
        grind
      · intro h
        have mul := Rat.mul_lt_mul_of_pos_right h bp
        have cmp : (k-2*Q)*B < 2*E := by
          apply Rat.intCast_lt_intCast.mp
          simp only [Rat.intCast_mul,intEq,ee]; grind
        have res := cc.2 cmp
        rw [intEq] at res
        change (z/u)*B = (Q : Rat)*B + (E : Rat)*f at corrected
        apply Rat.lt_of_mul_lt_mul_right (c := (B : Rat)) _ (Rat.le_of_lt bp)
        grind
    · intro k h
      have mul := congrArg (fun q : Rat => q*B) h
      have eqN : 2*N = k*B := by
        apply Rat.intCast_inj.mp
        simp only [Rat.intCast_mul]; grind
      by_cases even : k % 2 = 0
      · have k2 : k = 2*(k/2) := by omega
        have twoEq : 2*N = 2*((k/2)*B) := by
          calc 2*N = k*B := eqN
               _ = (2*(k/2))*B := congrArg (fun i : Int => i*B) k2
               _ = _ := by grind
        have ee : N - B*Q = (k/2-Q)*B := by grind
        by_cases a : k/2-Q ≤ -1
        · have t := Int.mul_le_mul_of_nonneg_right a (show 0 ≤ B by omega)
          grind
        by_cases a : 1 ≤ k/2-Q
        · have t := Int.mul_le_mul_of_nonneg_right a (show 0 ≤ B by omega)
          grind
        have hn : k/2-Q = 0 := by omega
        rw [hn] at ee; grind
      · have odd : k = 1+(k/2)*2 := by omega
        apply no_midpoint_multiple p B (k/2) b0 bT
        rwa [← odd, ← eqN]

/-- **Source:** Russinoff, §11.2, Lemma 11.3.
**Statement:** On a positive grid, the integer residual margin and the divisibility
of the doubled dividend index imply equal rounded corrected and true quotients.
**Proof:** Transfer all strict integer and midpoint comparisons. A midpoint would
make a positive smaller denominator divisible by the full precision power of two.
**Formalization:** The theorem covers every rounding mode provided by the grid API. -/
theorem correction_on_grid (p : Nat) (B N Q : Int) (u x z f : Rat) (mode : RoundingMode)
    (hu : 0 < u) (hx : 0 < x) (hz : 0 < z) (b0 : 0 < B) (bT : B < 2^p)
    (dividend : (2^p : Int) ∣ 2*N) (lo : -B < N-B*Q) (hi : N-B*Q < B)
    (fl : ((2^p : Int) : Rat)-1 < f*((2^p : Int) : Rat))
    (fh : f*((2^p : Int) : Rat) < ((2^p : Int) : Rat)+1)
    (exactIdx : (x/u)*B = (N : Rat)) (corrected : (z/u)*B = (Q : Rat)*B + (N-B*Q : Int)*f) :
    roundGrid mode u z = roundGrid mode u x := by
  rcases transfer p B N Q u x z f hu b0 bT dividend lo hi fl fh exactIdx corrected with eq | ⟨cuts, off⟩
  · rw [eq]
  · exact roundGrid_same_cuts mode u x z hx hz cuts off

private theorem transfer_binade (p : Nat) (B N Q H : Int) (u x z f : Rat) (e : Int)
    (mode : RoundingMode) (ugrid : u = binaryScale (e+1-p))
    (lower : binaryScale e = (H : Rat)*u) (upper : binaryScale (e+1) = 2*(H : Rat)*u)
    (hx : 0 < x) (ex : binaryExponent x = e) (b0 : 0 < B) (bT : B < 2^p)
    (dividend : (2^p : Int) ∣ 2*N) (lo : -B < N-B*Q) (hi : N-B*Q < B)
    (fl : ((2^p : Int) : Rat)-1 < f*((2^p : Int) : Rat))
    (fh : f*((2^p : Int) : Rat) < ((2^p : Int) : Rat)+1)
    (exactIdx : (x/u)*B = (N : Rat)) (corrected : (z/u)*B = (Q : Rat)*B + (N-B*Q : Int)*f) :
    roundPrecision mode p z = roundPrecision mode p x := by
  have hu : 0 < u := ugrid ▸ binaryScale_pos _
  rcases transfer p B N Q u x z f hu b0 bT dividend lo hi fl fh exactIdx corrected with eq | ⟨cuts, off⟩
  · rw [eq]
  have xx := binaryExponent_bounds x (Rat.ne_of_gt hx)
  rw [Rat.abs_of_nonneg (Rat.le_of_lt hx),ex,lower,upper] at xx
  have offLo := off (2*H)
  have cutLo := (cuts (2*H)).2
  have cutHi := (cuts (4*H)).1
  simp only [Rat.intCast_mul] at offLo cutLo cutHi
  have dx := Rat.div_mul_cancel (a := x) (Rat.ne_of_gt hu)
  have dz := Rat.div_mul_cancel (a := z) (Rat.ne_of_gt hu)
  have xl : (H : Rat) ≤ x/u := Rat.le_of_mul_le_mul_right (c := u) (by rw [dx]; grind) hu
  have xh : x/u < 2*(H : Rat) := (Rat.div_lt_iff hu).mpr (by grind)
  have l := cutLo (by grind)
  have h := cutHi (by grind)
  have zl : binaryScale e < z := by
    rw [lower]
    apply (Rat.lt_div_iff hu).mp
    grind
  have zh : z < binaryScale (e+1) := by
    rw [upper]
    apply (Rat.div_lt_iff hu).mp
    grind
  have zp := Std.lt_trans (binaryScale_pos e) zl
  have ez := exponent_of_interval zp (Rat.le_of_lt zl) zh
  simp only [roundPrecision,ex,ez,← ugrid]
  exact roundGrid_same_cuts mode u x z hx zp cuts off

/-- **Source:** Russinoff, §11.2, Lemma 11.3, rounding conclusion.
**Statement:** A faithful quotient and sufficiently accurate reciprocal produce the same
precision-rounded result for the correction and the exact quotient on their common binade.
**Proof:** Scale the two exact normalized inputs and the exact quotient candidate to integer
indices. The doubled dividend is a multiple of the full precision power of two. Apply
the integer cut-transfer theorem, including the two binade boundaries.
**Formalization:** The exponent is zero or minus one, and the residual in this statement is exact. -/
theorem finalCorrection_same_binade (p : Nat) (hp : 1 < p) (a b y q : Rat) (e : Int)
    (ab0 : 1 ≤ a) (ab1 : a < 2) (bb0 : 1 ≤ b) (bb1 : b < 2)
    (ea : precisionExact a p) (eb : precisionExact b p) (eq : precisionExact q p)
    (e_cases : e = 0 ∨ e = -1) (ex : binaryExponent (a/b) = e) (eqe : binaryExponent q = e)
    (faithful : (a/b-q).abs < binaryScale (e+1-p))
    (accurate : (1-b*y).abs < binaryScale (-(p : Int))) (mode : RoundingMode) :
    roundPrecision mode p (q+(a-b*q)*y) = roundPrecision mode p (a/b) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  let H : Int := 2^n
  let T : Int := 2^(n+1)
  let M : Int := if e = 0 then 1 else 2
  let u := binaryScale (e+1-((n+1 : Nat) : Int))
  let s := binaryScale (-(n : Int))
  let x := a/b
  let z := q+(a-b*q)*y
  have hT : T = 2*H := by dsimp [T,H]; rw [Int.pow_succ]; grind
  have castT : (T : Rat) = 2*(H : Rat) := by rw [hT]; simp
  have hs : 0 < s := binaryScale_pos _
  have hu : 0 < u := binaryScale_pos _
  have hHs : (H : Rat)*s = 1 := by
    have hs' : s = ((H : Rat))⁻¹ := by
      dsimp [s,binaryScale,H]
      rw [Rat.zpow_neg, Rat.zpow_natCast, Rat.intCast_pow]
      rfl
    rw [hs', Rat.mul_inv_cancel]
    dsimp [H]
    exact Rat.ne_of_gt (Rat.intCast_pos.mpr (Int.pow_pos (by decide : (0 : Int) < 2)))
  have hTp : (0 : Rat) < T := Rat.intCast_pos.mpr (Int.pow_pos (by decide : (0 : Int) < 2))
  have htS : binaryScale (-((n+1 : Nat) : Int)) * (T : Rat) = 1 := by
    change (2 : Rat)^(-((n+1 : Nat) : Int)) * (T : Rat) = 1
    have tcast : (T : Rat) = (2 : Rat)^(n+1) := by exact Rat.intCast_pow _ _
    rw [Rat.zpow_neg, Rat.zpow_natCast, ← tcast]
    exact Rat.inv_mul_cancel _ (Rat.ne_of_gt hTp)
  have sc : u = binaryScale e * s := by
    rw [← binaryScale_add]
    congr 1
    dsimp [u]
    congr 1
    omega
  have scM : binaryScale e*(M : Rat) = 1 := by
    dsimp [M]
    rcases e_cases with he|he <;> rw [he] <;> decide +kernel
  have low : binaryScale e = (H : Rat)*u := by rw [sc]; grind
  have upp : binaryScale (e+1) = 2*(H : Rat)*u := by
    rw [binaryScale_add, low]
    change _*(2 : Rat) = _
    grind
  have hUM : u*((H : Rat)*M) = 1 := by rw [sc]; grind
  have exp0 (v : Rat) (l : 1 ≤ v) (h : v < 2) : binaryExponent v = 0 :=
    exponent_of_interval (by grind) (by simpa [show binaryScale 0 = 1 by decide +kernel] using l)
      (by change v < binaryScale 1; rw [show binaryScale 1 = 2 by decide +kernel]; exact h)
  have inputU (v : Rat) (l : 1 ≤ v) (h : v < 2) : binaryScale (unitExponent v (n+1)) = s := by
    dsimp [unitExponent,s]
    rw [exp0 v l h]
    congr 1; omega
  obtain ⟨A, aA⟩ := (precisionExact_iff_grid ..).mp ea
  obtain ⟨B, bB⟩ := (precisionExact_iff_grid ..).mp eb
  obtain ⟨Q, qQ⟩ := (precisionExact_iff_grid ..).mp eq
  rw [inputU a ab0 ab1] at aA
  rw [inputU b bb0 bb1] at bB
  change q = (Q : Rat) * binaryScale (binaryExponent q + 1 - ((n+1 : Nat) : Int)) at qQ
  rw [eqe] at qQ
  change q = (Q : Rat)*u at qQ
  have bp : 0 < b := by grind
  have xp : 0 < x := (Rat.lt_div_iff bp).mpr (by grind)
  have bx : x*b = a := Rat.div_mul_cancel (Rat.ne_of_gt bp)
  have hpH : (0 : Rat) < H := by grind
  have hbB : (B : Rat) = b*H := by grind
  have haA : (A : Rat) = a*H := by grind
  have bpos : 0 < B := Rat.intCast_pos.mp (by rw [hbB]; exact Rat.mul_pos bp hpH)
  have bmax : B < T := by
    apply Rat.intCast_lt_intCast.mp
    rw [hbB,castT]
    exact Rat.mul_lt_mul_of_pos_right bb1 hpH
  let N := A*H*M
  have hdvd : (2^(n+1) : Int) ∣ 2*N := ⟨A*M,by change 2*(A*H*M) = T*(A*M); rw [hT]; grind⟩
  have nu : (N : Rat)*u = (A : Rat) := by
    dsimp [N]; simp only [Rat.intCast_mul]; grind
  have dix := Rat.div_mul_cancel (a := x) (Rat.ne_of_gt hu)
  have diz := Rat.div_mul_cancel (a := z) (Rat.ne_of_gt hu)
  have nb : x*(B : Rat) = (A : Rat) := by grind
  have eqIdx : (x/u)*(B : Rat) = (N : Rat) := by
    have hh : ((x/u)*B)*u = (N : Rat)*u := by grind
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [hh]; exact Rat.le_refl) hu)
      (Rat.le_of_mul_le_mul_right (by rw [hh]; exact Rat.le_refl) hu)
  have residual : ((N-B*Q : Int) : Rat)*u = (x-q)*B := by simp only [Rat.intCast_sub,Rat.intCast_mul]; grind
  have eqCorrect : (z/u)*B = (Q : Rat)*B + ((N-B*Q : Int) : Rat)*(b*y) := by
    have hh : ((z/u)*B)*u = ((Q : Rat)*B + ((N-B*Q : Int) : Rat)*(b*y))*u := by
      change (q+(a-b*q)*y)/u*u = q+(a-b*q)*y at diz
      grind
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [hh]; exact Rat.le_refl) hu)
      (Rat.le_of_mul_le_mul_right (by rw [hh]; exact Rat.le_refl) hu)
  have ⟨ql,qu⟩ := abs_upper faithful
  change -u < x-q at ql
  change x-q < u at qu
  have bo := cast_lt bpos
  have h1 := Rat.mul_lt_mul_of_pos_right ql bo
  have h2 := Rat.mul_lt_mul_of_pos_right qu bo
  have il : -B < N-B*Q := Rat.intCast_lt_intCast.mp (Rat.lt_of_mul_lt_mul_right (c := u)
    (by simp only [Rat.intCast_neg]; grind) (Rat.le_of_lt hu))
  have ih : N-B*Q < B := Rat.intCast_lt_intCast.mp (Rat.lt_of_mul_lt_mul_right (c := u) (by grind) (Rat.le_of_lt hu))
  have ⟨yl,yu⟩ := abs_upper accurate
  have yl' := Rat.mul_lt_mul_of_pos_right yl hTp
  have yu' := Rat.mul_lt_mul_of_pos_right yu hTp
  exact transfer_binade (n+1) B N Q H u x z (b*y) e mode rfl low upp xp ex bpos bmax
    hdvd il ih (by change (T : Rat)-1 < b*y*T; grind) (by change b*y*T < (T : Rat)+1; grind) eqIdx eqCorrect

end FormalArithmetic.Div
