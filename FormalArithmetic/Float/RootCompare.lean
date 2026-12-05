import FormalArithmetic.Float.ScaledRoot

/-!
# Comparing a square to the radicand

Picture the root and a representable candidate on a number line. The
rounder needs their order, including whether they coincide. The odd-root
value gives the same ordering against a candidate with one bit less
precision. To prove this, cross-multiply the rational quantities. The
normalizing scale and the grid denominator cancel, leaving exactly the
comparison between squares made during trial extraction.

## Use the root estimate as a comparator

A next stage may need to know on which side of the root an
exactly representable positive candidate $q$ lies. Asking the
same question about $q^2$ and the radicand can require a wider
datapath. The odd root gives a short comparison target after
the root computation. For $x=2$ the approximation with $n=3$
is $11/8$. The three-bit candidates $5/4$ and $3/2$ straddle
it, and their squares $25/16$ and $9/4$ straddle 2. If $x=9/4$
and $q=3/2$, both comparisons give equality.

`rootApprox_compare_grid` handles the local grid. Lemma 7.18
also covers candidates of the same significant precision whose
exponents differ from the root exponent. The proof in
`rootApprox_compare_exact` uses `rootApprox_range` to settle
those cases at the power-of-two boundaries before invoking
the grid comparison.
-/

namespace FormalArithmetic.Float

private abbrev cmp (a b : Rat) := compareOfLessAndEq a b

private theorem cmpCast (a b : Nat) : cmp (a : Rat) (b : Rat) = compare a b := by
  by_cases h : a < b
  · rw [Nat.compare_eq_lt.mpr h]
    exact compareOfLessAndEq_eq_lt.mpr (Rat.natCast_lt_natCast.mpr h)
  · by_cases e : a = b
    · subst b
      simp [cmp, compareOfLessAndEq, Rat.lt_irrefl]
    · rw [Nat.compare_eq_gt.mpr (by omega)]
      simp [cmp, compareOfLessAndEq, Rat.natCast_lt_natCast, h, e]

private theorem cmpMul (a b c : Rat) (hc : 0 < c) : cmp (a*c) (b*c) = cmp a b := by
  have eq : a * c = b * c ↔ a = b := by
    constructor
    · intro h
      simpa [Rat.mul_div_cancel (Rat.ne_of_gt hc)] using congrArg (· / c) h
    · rintro rfl
      rfl
  simp only [cmp, compareOfLessAndEq, Rat.mul_lt_mul_right hc, eq]

private theorem scalePow (n : Nat) : binaryScale n = ((2 ^ n : Nat) : Rat) := by
  simp [binaryScale, Rat.zpow_natCast]

private theorem ratio {y : Rat} (hy : 0 < y) : y * (y.den : Rat) = (y.num.toNat : Rat) := by
  have hn : 0 < y.num := by simpa [Rat.lt_iff] using hy
  have cast : (y.num.toNat : Int) = y.num := Int.toNat_of_nonneg (by omega)
  conv => lhs; lhs; rw [← Rat.mkRat_self y, Rat.mkRat_eq_div]
  rw [Rat.div_mul_cancel, ← Rat.intCast_natCast, cast]
  exact fun h => y.den_nz (Rat.natCast_eq_zero_iff.mp h)

private theorem coarse_is_double (x : Rat) (n : Nat) :
    binaryScale (rootShift x - n) = 2 * binaryScale (rootShift x - n - 1) := by
  calc
    _ = binaryScale (1 + (rootShift x - n - 1)) := by congr 1; omega
    _ = _ := by rw [binaryScale_add]; rfl

/-- **Source:** Russinoff, Chapter 7, §§7.2–7.3, Lemmas 7.12 and 7.18.
**Statement:** For every integer multiple of the coarse local root grid, comparing its square
to the positive radicand agrees with comparing it to the rational approximation.
**Proof:** Multiply each side of the comparison by the positive common denominator. Powers
of two cancel to give exactly the comparison `oddRoot_compare` on the normalized integer ratio.
**Formalization:** The fine-root precision is `n+1`. Coarse candidates have arbitrary
nonnegative numerators at signed grid exponent `rootShift x - n`. -/
theorem rootApprox_compare_grid (x : Rat) (hx : 0 < x) (n q : Nat) :
    let c := (q : Rat) * binaryScale (rootShift x - n)
    compareOfLessAndEq (c*c) x = compareOfLessAndEq c (rootApprox x n) := by
  let y := rootNormalized x
  let a := y.num.toNat
  let b := y.den
  let t := oddRoot a b n
  let s := binaryScale (rootShift x)
  let u := binaryScale (rootShift x - n)
  let f := binaryScale (rootShift x - n - 1)
  let m : Rat := (2 ^ n : Nat)
  let c := (q : Rat) * u
  have hnorm := rootNormalized_bounds x hx
  have yPos : 0 < y := Std.lt_of_lt_of_le (by decide +kernel : (0:Rat)<1/4) hnorm.1
  have divEq : y * (b : Rat) = a := ratio yPos
  have bPos : (0:Rat) < b := Rat.natCast_lt_natCast.mpr (Nat.pos_of_ne_zero y.den_nz)
  have bounded : a < b := Rat.natCast_lt_natCast.mp (by
    rw [← divEq]
    simpa using (Rat.mul_lt_mul_of_pos_right hnorm.2 bPos))
  have uPos : 0 < u := binaryScale_pos _
  have fPos : 0 < f := binaryScale_pos _
  have sPos : 0 < s := binaryScale_pos _
  have mPos : 0 < m := Rat.natCast_lt_natCast.mpr (Nat.two_pow_pos n)
  have uScale : u * m = s := by
    dsimp only [u, m, s]
    rw [← scalePow, ← binaryScale_add, Int.sub_add_cancel]
  have xEq : x * (b:Rat) = (a:Rat) * (s*s) := by
    have yEq : y * (s*s) = x := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos sPos sPos))
    rw [← yEq, ← divEq]
    grind only
  have pow4 : ((4^n : Nat) : Rat) = m * m := by
    have hp : 4 ^ n = (2 ^ n) * (2 ^ n) := by
      rw [show (4:Nat)=2*2 by decide, Nat.mul_pow]
    rw [hp, Rat.natCast_mul]
  let weight := (b:Rat) * (m*m)
  have wPos : 0 < weight := Rat.mul_pos bPos (Rat.mul_pos mPos mPos)
  have sSqPos := Rat.mul_pos sPos sPos
  have left : (c*c) * weight = ((q^2*b : Nat):Rat) * (s*s) := by
    simp only [c, weight, Rat.natCast_mul, Rat.natCast_pow, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    rw [← uScale]
    grind only
  have right : x * weight = ((a * 4^n : Nat):Rat) * (s*s) := by
    dsimp only [weight]
    rw [← Rat.mul_assoc, xEq, Rat.natCast_mul, pow4]
    grind only
  have qEq : c = ((2*q : Nat):Rat)*f := by
    dsimp only [c, u, f]
    rw [coarse_is_double, Rat.natCast_mul, Rat.natCast_ofNat]
    grind only
  change cmp (c*c) x = cmp c ((t:Rat)*f)
  rw [← cmpMul _ _ weight wPos, left, right, cmpMul _ _ _ sSqPos, cmpCast,
      oddRoot_compare a b n q bounded, qEq, cmpMul _ _ _ fPos, cmpCast]

private theorem cmpGt {a b : Rat} : cmp a b = .gt ↔ b < a := by
  unfold cmp compareOfLessAndEq
  split <;> (try split) <;> grind only

private theorem square_lt {a b : Rat} (ha : 0 ≤ a) (h : a < b) : a*a < b*b := by
  have hb : 0 < b := Std.lt_of_le_of_lt ha h
  exact Std.lt_of_le_of_lt (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h) ha)
    (Rat.mul_lt_mul_of_pos_right h hb)

/-- **Source:** Russinoff, Chapter 7, §§7.2–7.3, Lemmas 7.7 and 7.13.
**Statement:** The approximation lies in the root binade and its endpoint squares bracket the input.
**Proof:** Apply the coarse-grid comparison at each binade endpoint after normalizing the radicand.
**Formalization:** The positive coarse precision ensures the lower endpoint is on its grid. -/
theorem rootApprox_range (x : Rat) (hx : 0 < x) (n : Nat) (hn : 0 < n) :
    let l := binaryScale (rootShift x - 1)
    let h := binaryScale (rootShift x)
    l*l ≤ x ∧ x < h*h ∧ l ≤ rootApprox x n ∧ rootApprox x n < h := by
  let lo := binaryScale (rootShift x - 1)
  let hi := binaryScale (rootShift x)
  let u := binaryScale (rootShift x - n)
  have hiSq := Rat.mul_pos (binaryScale_pos (rootShift x)) (binaryScale_pos (rootShift x))
  have yEq : rootNormalized x * (hi*hi) = x := Rat.div_mul_cancel (Rat.ne_of_gt hiSq)
  have hDouble : hi = 2*lo := by
    dsimp only [hi, lo]
    calc
      _ = binaryScale (1 + (rootShift x - 1)) := by congr 1; omega
      _ = _ := by rw [binaryScale_add]; rfl
  obtain ⟨h₁, h₂⟩ := rootNormalized_bounds x hx
  have low : lo*lo ≤ x := by
    have raw := Rat.mul_le_mul_of_nonneg_right h₁ (Rat.le_of_lt hiSq)
    change 1/4 * (hi*hi) ≤ rootNormalized x * (hi*hi) at raw
    rw [yEq, hDouble] at raw
    grind only
  have high : x < hi*hi := by
    have raw := Rat.mul_lt_mul_of_pos_right h₂ hiSq
    change rootNormalized x * (hi*hi) < 1 * (hi*hi) at raw
    simpa only [yEq, Rat.one_mul] using raw
  have loWeight : (((2^(n-1) : Nat)) : Rat) * u = lo := by
    rw [← scalePow, ← binaryScale_add]
    congr 1
    omega
  have hiWeight : (((2^n : Nat)) : Rat) * u = hi := by
    rw [← scalePow, ← binaryScale_add]
    congr 1
    omega
  have loCmp := rootApprox_compare_grid x hx n (2^(n-1))
  have hiCmp := rootApprox_compare_grid x hx n (2^n)
  change cmp ((↑(2^(n-1) : Nat)*u)*(↑(2^(n-1) : Nat)*u)) x = cmp (↑(2^(n-1) : Nat)*u) _ at loCmp
  change cmp ((↑(2^n : Nat)*u)*(↑(2^n : Nat)*u)) x = cmp (↑(2^n : Nat)*u) _ at hiCmp
  rw [loWeight] at loCmp
  rw [hiWeight] at hiCmp
  refine ⟨low, high, Rat.not_lt.mp (fun bad => ?_), cmpGt.mp (hiCmp ▸ cmpGt.mpr high)⟩
  exact Rat.not_lt.mpr low (cmpGt.mp (loCmp.symm ▸ cmpGt.mpr bad))

/-- **Source:** Russinoff, Chapter 7, §7.3, Lemma 7.18.
**Statement:** For a positive candidate exact at precision `n`, its square has the same
three-way comparison to the radicand as the candidate has to the `n+1`-bit root reference.
**Proof:** Inputs in the root exponent interval have an integer coarse-grid index. Apply the
grid comparison there. Outside this interval both orderings follow from the square bounds.
**Formalization:** Test strict order and equality using the standard `compareOfLessAndEq`
on rational numbers. No value of an irrational square root is assumed. -/
theorem rootApprox_compare_exact (x q : Rat) (hx : 0 < x) (hq : 0 < q)
    (n : Nat) (hn : 0 < n) (hexact : precisionExact q n) :
    compareOfLessAndEq (q*q) x = compareOfLessAndEq q (rootApprox x n) := by
  let e := rootShift x
  let lo := binaryScale (e-1)
  let hi := binaryScale e
  obtain ⟨lx, ux, ly, uy⟩ := rootApprox_range x hx n hn
  by_cases below : q < lo
  · have sq := Std.lt_of_lt_of_le (square_lt (Rat.le_of_lt hq) below) lx
    have side := Std.lt_of_lt_of_le below ly
    rw [compareOfLessAndEq_eq_lt.mpr sq, compareOfLessAndEq_eq_lt.mpr side]
  by_cases above : hi ≤ q
  · have hiPos := binaryScale_pos e
    have sq : hi*hi ≤ q*q := Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left above (Rat.le_of_lt hiPos))
      (Rat.mul_le_mul_of_nonneg_right above (Rat.le_of_lt hq))
    change cmp (q*q) x = cmp q _
    rw [cmpGt.mpr (Std.lt_of_lt_of_le ux sq), cmpGt.mpr (Std.lt_of_lt_of_le uy above)]
  have lq : binaryScale (e-1) ≤ q := Rat.not_lt.mp below
  have uq : q < binaryScale ((e-1)+1) := by simpa only [Int.sub_add_cancel] using Rat.not_le.mp above
  have expo := exponent_of_interval hq lq uq
  obtain ⟨i, repr⟩ := (precisionExact_iff_grid q n).mp hexact
  rw [unitExponent, expo, Int.sub_add_cancel] at repr
  have iPos : 0 < (i:Rat) := by
    rw [repr] at hq
    apply (Rat.mul_lt_mul_right (binaryScale_pos (e-n))).mp
    simpa only [Rat.zero_mul] using hq
  have iNat : (i.toNat : Int) = i := by
    have pos : 0 < i := Rat.intCast_lt_intCast.mp iPos
    omega
  have reprNat : q = (i.toNat : Rat) * binaryScale (rootShift x - n) := by
    simpa only [← Rat.intCast_natCast, iNat] using repr
  rw [reprNat]
  exact rootApprox_compare_grid x hx n i.toNat

end FormalArithmetic.Float
