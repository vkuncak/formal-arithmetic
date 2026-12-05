import FormalArithmetic.Float.ExactGrid

/-!
# Normalized binary significands

Moving the binary point in $1101_2$ changes the scale while preserving
the sequence of significant bits. Normalization gives that sequence a
standard starting place, with its first one just to the left of the point.
The exponent remembers how far the point moved and the sign is stored
separately. For example, $-13/8$ decomposes as
$-1\cdot(13/8)\cdot 2^0$, and $13/32$ decomposes as
$1\cdot(13/8)\cdot 2^{-2}$. Both have the same significant bits, $1.101$ in
binary, even though their binary points start in different places.

## Finding the leading bit

A rational such as $1/3$ has infinitely many binary digits, yet finding
its exponent takes only a finite comparison. Each nonzero rational
magnitude is in exactly one interval $[2^e,2^{e+1})$.
To find it, move the binary point to the right by the bit length of the
denominator. The scaled magnitude is at least one. The leading bit of its
integer part now gives the exponent, after subtracting the shift.
The method uses integer logarithms, including for a non-dyadic input such as
$1/3$ with exponent $-2$ and significand $4/3$.

In the rational algorithm, a magnitude $a/b>0$ has integer numerator $a\ge 1$
and denominator $b\ge 1$. Take $k$ to be the bit length of $b$, so $2^k>b$
and $v=2^ka/b\ge 1$. If $j$ is the index of the leading one in
$\lfloor v\rfloor$, then $2^j\le v<2^{j+1}$. Both endpoints are integers,
so taking the floor leaves this power-of-two interval intact. Subtracting the
initial shift gives $e=j-k$. For $1/3$, the shift is two places, $v=4/3$,
and the leading-one index is zero. A binary datapath with the binary point
already known can locate the same leading one by counting the zeros above it.

Russinoff §4.1, Definition 4.1 specifies `binaryExponent`, `significand`, and
`FormalArithmetic.Float.sign`. The theorem `binaryExponent_bounds` checks that
the computed exponent identifies the correct interval. The converse theorem
`exponent_of_interval` lets a circuit proof establish a proposed exponent by
checking the two endpoint inequalities. `significand_bounds` gives the range
$[1,2)$ for nonzero inputs, and `decompose` gives exact reconstruction, as in
Lemma 4.1. Zero has its own all-zero decomposition in `decompose_zero`. Signed
zero is an encoding concern and is handled separately by `decode_zero` in
Chapter 5.

```lean
import FormalArithmetic.Float.Normalization
open FormalArithmetic.Float

#eval (binaryExponent (-1/3), significand (-1/3)) -- (-2, 4/3)
```
-/

namespace FormalArithmetic.Float

private def denominatorShift (m : Rat) : Nat := m.den.log2 + 1

private def positiveExponent (m : Rat) : Int :=
  let s := denominatorShift m
  let scaled := m * binaryScale s
  (scaled.floor.toNat.log2 : Int) - s

/-- **Source:** Russinoff, Chapter 4, Def. 4.1.
**Definition:** Return the binary exponent of a signed rational, with exponent zero at zero.
**Rationale:** One integer logarithm after scaling by the denominator bit length locates the leading bit.
**Formalization:** Work on the magnitude and subtract the initial shift from the logarithm. -/
def binaryExponent (x : Rat) : Int := if x = 0 then 0 else positiveExponent x.abs

/-- **Source:** Russinoff, Chapter 4, Def. 4.1.
**Definition:** The significand is the unsigned magnitude scaled by its binary exponent.
**Rationale:** Removing the highest power of two normalizes the magnitude.
**Formalization:** Divide the rational absolute value by a strictly positive binary scale. -/
def significand (x : Rat) : Rat := x.abs / binaryScale (binaryExponent x)

/-- **Source:** Russinoff, Chapter 4, Def. 4.1.
**Definition:** The sign is zero, one, or minus one.
**Rationale:** The magnitude alone does not determine the sign of a nonzero input.
**Formalization:** Use exact comparisons on rationals. -/
def sign (x : Rat) : Rat := if x = 0 then 0 else if x < 0 then -1 else 1

private theorem natScale (n : Nat) : binaryScale n = ((2 ^ n : Nat) : Rat) := by
  simp [binaryScale, Rat.zpow_natCast]

private theorem shifted_one_le (m : Rat) (hm : 0 < m) :
    1 ≤ m * binaryScale (denominatorShift m) := by
  have hn : 0 < m.num := by simpa [Rat.lt_iff] using hm
  have hd : m * (m.den : Rat) = (m.num : Rat) := by
    conv => lhs; lhs; rw [← Rat.mkRat_self m, Rat.mkRat_eq_div]
    exact Rat.div_mul_cancel (fun h => m.den_nz (Rat.natCast_eq_zero_iff.mp h))
  have hden : (m.den : Rat) ≤ binaryScale (denominatorShift m) := by
    rw [natScale, Rat.natCast_le_natCast]
    exact Nat.le_of_lt Nat.lt_log2_self
  have h := Rat.mul_le_mul_of_nonneg_left hden (Rat.le_of_lt hm)
  rw [hd] at h
  have hnum : (1 : Rat) ≤ m.num := (Rat.intCast_le_intCast (a := 1) (b := m.num)).mpr (by omega)
  exact Rat.le_trans hnum h

private theorem floorLog_bounds (y : Rat) (hy : 1 ≤ y) :
    binaryScale (y.floor.toNat.log2 : Int) ≤ y ∧
      y < binaryScale ((y.floor.toNat.log2 + 1 : Nat) : Int) := by
  have hf : (1 : Int) ≤ y.floor := Rat.le_floor_iff.mpr hy
  have hn : y.floor.toNat ≠ 0 := by omega
  have he : (y.floor.toNat : Int) = y.floor := by omega
  rw [natScale, natScale]
  constructor
  · apply Rat.le_trans _ (Rat.floor_le _)
    rw [← he]
    exact Rat.natCast_le_natCast.mpr (Nat.log2_self_le hn)
  · change y < (((2 ^ (y.floor.toNat.log2 + 1) : Nat) : Int) : Rat)
    apply Rat.floor_lt_iff.mp
    rw [← he]
    exact Int.ofNat_lt.mpr Nat.lt_log2_self

private theorem positiveExponent_bounds (m : Rat) (hm : 0 < m) :
    binaryScale (positiveExponent m) ≤ m ∧ m < binaryScale (positiveExponent m + 1) := by
  let s : Int := denominatorShift m
  let y := m * binaryScale s
  let n : Nat := y.floor.toNat.log2
  obtain ⟨hl, hu⟩ := floorLog_bounds y (shifted_one_le m hm)
  have he : positiveExponent m + s = n := by unfold positiveExponent; dsimp [s, n, y]; omega
  have hsucc : positiveExponent m + 1 + s = ((n+1 : Nat) : Int) := by omega
  constructor
  · apply Rat.le_of_mul_le_mul_right (c := binaryScale s) _ (binaryScale_pos _)
    rwa [← binaryScale_add, he]
  · apply Rat.lt_of_mul_lt_mul_right (c := binaryScale s) _ (Rat.le_of_lt (binaryScale_pos _))
    rwa [← binaryScale_add, hsucc]

/-- **Source:** Russinoff, Chapter 4, Def. 4.1.
**Statement:** The returned exponent brackets the magnitude between consecutive powers of two.
**Proof:** The shifted magnitude is at least one, and flooring preserves comparisons with integer powers of two.
**Formalization:** Use both bounds for the natural-number logarithm, then cancel the scale. -/
theorem binaryExponent_bounds (x : Rat) (hx : x ≠ 0) :
    binaryScale (binaryExponent x) ≤ x.abs ∧ x.abs < binaryScale (binaryExponent x + 1) := by
  simpa [binaryExponent, hx] using positiveExponent_bounds x.abs (Rat.abs_pos_iff.mpr hx)

/-- **Source:** Russinoff, Chapter 4, §4.1.
**Statement:** The significand of every nonzero rational lies between one (inclusive) and two.
**Proof:** Divide the exponent bounds by their positive lower endpoint.
**Formalization:** Rewrite the next power as twice the lower power. -/
theorem significand_bounds (x : Rat) (hx : x ≠ 0) :
    1 ≤ significand x ∧ significand x < 2 := by
  obtain ⟨hl, hu⟩ := binaryExponent_bounds x hx
  have hp := binaryScale_pos (binaryExponent x)
  unfold significand
  constructor
  · apply Rat.le_of_mul_le_mul_right (c := binaryScale (binaryExponent x)) _ hp
    simpa [Rat.div_mul_cancel (Rat.ne_of_gt hp)] using hl
  · apply (Rat.div_lt_iff hp).mpr
    rw [binaryScale_add] at hu
    simpa [binaryScale, Rat.mul_comm] using hu

/-- **Source:** Russinoff, Chapter 4, Lemma 4.1.
**Statement:** Sign, significand, and the power of two reconstruct every rational input.
**Proof:** Cancel the positive scale and split on zero and the sign of the input.
**Formalization:** Use absolute value in the negative and nonnegative cases. -/
theorem decompose (x : Rat) : sign x * significand x * binaryScale (binaryExponent x) = x := by
  rw [Rat.mul_assoc, significand, Rat.div_mul_cancel (Rat.ne_of_gt (binaryScale_pos _))]
  unfold sign
  split
  · simp_all
  · split
    next h => simp [Rat.abs_of_nonpos (Rat.le_of_lt h), Rat.neg_mul]
    next h => simp [Rat.abs_of_nonneg (Rat.not_lt.mp h)]

/-- **Source:** Russinoff, Chapter 4, Def. 4.1.
**Statement:** Zero has zero sign, exponent, and significand.
**Proof:** Evaluate the zero branches and simplify the absolute value.
**Formalization:** The convention makes the three component functions total. -/
theorem decompose_zero : sign 0 = 0 ∧ binaryExponent 0 = 0 ∧ significand 0 = 0 := by
  simp [sign, binaryExponent, significand, binaryScale, Rat.div_def]

/-- **Source:** Chapter 4, §4.1, bounds between consecutive binary powers.
**Statement:** Increasing an integer exponent never decreases the corresponding binary scale.
**Proof:** Factor out the lower power and compare the remaining natural power of two with one.
**Formalization:** Only the exponent difference is converted to a natural number. -/
theorem binaryScale_le (a b : Int) (h : a ≤ b) : binaryScale a ≤ binaryScale b := by
  have he : b = a + ((b-a).toNat : Int) := by omega
  conv => rhs; rw [he, binaryScale_add, natScale]
  have ho : (1 : Rat) ≤ ((2^((b-a).toNat) : Nat) : Rat) :=
    (Rat.natCast_le_natCast (a := 1)).mpr (Nat.two_pow_pos _)
  simpa using Rat.mul_le_mul_of_nonneg_left ho (Rat.le_of_lt (binaryScale_pos a))

private theorem scale_double (e : Int) : binaryScale (e+1) = binaryScale e * 2 := by
  rw [binaryScale_add]
  rfl

/-- **Source:** Chapter 4, Definition 4.1.
**Statement:** Membership of a positive rational in a specified power-of-two interval determines its exponent.
**Proof:** Compare the interval to the bounds for the computed exponent and use monotonicity of powers of two.
**Formalization:** The lower endpoint is inclusive and the upper endpoint is strict. -/
theorem exponent_of_interval {x : Rat} (hx : 0 < x) {e : Int}
    (hl : binaryScale e ≤ x) (hu : x < binaryScale (e+1)) : binaryExponent x = e := by
  obtain ⟨h₁, h₂⟩ := binaryExponent_bounds x (Rat.ne_of_gt hx)
  rw [Rat.abs_of_nonneg (Rat.le_of_lt hx)] at h₁ h₂
  by_cases h : binaryExponent x < e
  · have := binaryScale_le (binaryExponent x + 1) e (by omega)
    grind
  · by_cases h' : e < binaryExponent x
    · have := binaryScale_le (e + 1) _ (by omega : e+1 ≤ binaryExponent x)
      grind
    · omega

private theorem exponent_mono {x y : Rat} (hx : 0 < x) (hxy : x ≤ y) :
    binaryExponent x ≤ binaryExponent y := by
  have hy : 0 < y := by grind
  obtain ⟨hl, _⟩ := binaryExponent_bounds x (Rat.ne_of_gt hx)
  obtain ⟨_, hu⟩ := binaryExponent_bounds y (Rat.ne_of_gt hy)
  rw [Rat.abs_of_nonneg (Rat.le_of_lt hx)] at hl
  rw [Rat.abs_of_nonneg (Rat.le_of_lt hy)] at hu
  by_cases hn : binaryExponent x ≤ binaryExponent y
  · exact hn
  · have := binaryScale_le (binaryExponent y + 1) (binaryExponent x) (by omega)
    grind

/-!
## Spacing and representable neighbors

How far apart are the numbers that a significand can distinguish?
Fix a positive precision $p$ that counts the leading bit. The exponent
interval $[2^e,2^{e+1})$, also called a binade, has grid spacing
$u=2^{e+1-p}$. At this precision each positive point in that binade has the
form $Iu$ with $2^{p-1}\le I\le 2^p-1$. The least significant retained bit
has weight $u$. For example, at $p=3$ the value $3/2$ is $6\cdot 1/4$, while
$13/8$ lies between indices six and seven. Adding a fourth significant bit
halves the step, making $13/8$ exact as $13\cdot 1/8$.

Russinoff §4.2, Definition 4.2 and Lemma 4.8(e) express the same condition as
an integer test. `unitExponent` gives the exponent of the step, while
`precisionExact_iff_grid` turns `precisionExact` into its signed integer
witness. In the implementation, exactness is tested by seeing whether
`gridTruncate` fixes the value. Widening preserves exactness because every
coarser step is an integer number of finer steps. `precisionExact_mono`
captures this fact for use in later arithmetic proofs.

With three significant bits the positive exact values around one are
$7/8$, $1$, and $5/4$. Below one the spacing is $1/8$, whereas above one
it is $1/4$. The predecessor calculation uses the smaller step at this
boundary. To prove adjacency we express two values on a common grid,
where their ordered integer indices differ by at least one. This jump
in spacing also explains why a distance in units of the last place
(ulps) must be tied to a scale.
[Unit in the last place on Wikipedia](https://en.wikipedia.org/wiki/Unit_in_the_last_place)

For a positive exact input, `nextPositive` adds one step (Definition 4.3).
The last three-bit index in $[1,2)$ gives $7/4$, and adding $1/4$ reaches
$2$, the first point in the next binade. Going downward from a power of
two, `previousPositive` instead subtracts the finer step of the binade
being entered (Definition 4.4). Together, `nextPositive_exact` and
`nextPositive_le` show that the computed successor is exact and every
larger exact value is at least that far away. Likewise,
`previousPositive_correct` verifies the predecessor and its return step,
while `le_previousPositive` bounds all smaller positive exact values.
These neighbor operations use unrestricted exponents. The fixed exponent
range and bottom subnormal grid enter in `Format`, and `roundPrecision`
uses the local spacing to decide between neighboring grid points in Chapter 6.

For a comparison with another formalization, Boldo and Melquiond's
Flocq paper describes fixed-point and floating-point formats using a
function that selects the exponent of the grid. Its examples explain
how proofs about spacing can be shared across formats.
[Flocq paper](https://doi.org/10.1109/ARITH.2011.40) · [Authors’ open PDF](https://guillaume.melquiond.fr/doc/11-arith20-article.pdf)

```lean
import FormalArithmetic.Float.Normalization
open FormalArithmetic.Float

#eval (previousPositive 1 3, nextPositive 1 3) -- (7/8, 5/4)
```
-/

/-- **Source:** Russinoff, Chapter 4, §4.2.
**Definition:** A number with exponent e and precision p uses grid exponent e+1−p.
**Rationale:** The least significant bit of a p-bit significand is p−1 places below its leading bit.
**Formalization:** Use integer subtraction so very small values retain their negative exponent. -/
def unitExponent (x : Rat) (p : Nat) : Int := binaryExponent x + 1 - p

/-- **Source:** Russinoff, Chapter 4, Def. 4.2 and Lemma 4.8(e).
**Definition:** The value is exact at p bits when it is a multiple of its local spacing.
**Rationale:** A grid truncation fixes precisely those inputs that already have an integral grid index.
**Formalization:** Use decidable equality of rationals at a signed grid exponent. -/
abbrev precisionExact (x : Rat) (p : Nat) : Prop :=
  gridTruncate x (-(unitExponent x p)) = x

private def onGrid (x : Rat) (e : Int) : Prop := ∃ i : Int, x = (i : Rat) * binaryScale e

private theorem trunc_onGrid_iff (x : Rat) (e : Int) : gridTruncate x (-e) = x ↔ onGrid x e := by
  rw [gridTruncate_eq_floor]
  have hs : binaryScale (-e) = (binaryScale e)⁻¹ := Rat.zpow_neg _ _
  rw [hs, Rat.div_def, Rat.inv_inv]
  constructor
  · exact fun h => ⟨_, h.symm⟩
  · rintro ⟨i, rfl⟩
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt (binaryScale_pos e)),
      Rat.mul_one, Rat.floor_intCast]

/-- **Source:** Chapter 4, Lemma 4.8(e).
**Statement:** Precision-exact rationals are precisely the integer multiples of their local spacing.
**Proof:** Expand grid truncation as an integer floor scaled by the grid step.
**Formalization:** Return an integer witness that can be positive, zero, or negative. -/
theorem precisionExact_iff_grid (x : Rat) (p : Nat) :
    precisionExact x p ↔ ∃ i : Int, x = (i : Rat) * binaryScale (unitExponent x p) :=
  trunc_onGrid_iff x (unitExponent x p)

private theorem grid_refine {x : Rat} {a b : Int} (hx : onGrid x a) (h : b ≤ a) :
    onGrid x b := by
  obtain ⟨i, hi⟩ := hx
  let n := (a-b).toNat
  have he : a = (n : Int) + b := by dsimp [n]; omega
  refine ⟨i * (2^n : Nat), ?_⟩
  rw [hi, he, binaryScale_add, natScale, Rat.intCast_mul, Rat.intCast_natCast, Rat.mul_assoc]

private theorem power_onGrid (a b : Int) (h : b ≤ a) : onGrid (binaryScale a) b :=
  grid_refine ⟨1, by simp⟩ h

private theorem grid_add_step {x : Rat} {e : Int} (hx : onGrid x e) : onGrid (x + binaryScale e) e := by
  obtain ⟨i, rfl⟩ := hx
  exact ⟨i+1, by simp [Rat.add_mul]⟩

private theorem grid_sub_step {x : Rat} {e : Int} (hx : onGrid x e) : onGrid (x - binaryScale e) e := by
  obtain ⟨i, rfl⟩ := hx
  exact ⟨i-1, by simp [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]⟩

private theorem grid_spacing {x y : Rat} {e : Int} (hx : onGrid x e) (hy : onGrid y e) (hxy : x < y) :
    x + binaryScale e ≤ y := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hij := Rat.intCast_lt_intCast.mp ((Rat.mul_lt_mul_right (binaryScale_pos e)).mp hxy)
  have hcast : ((i+1 : Int) : Rat) ≤ j := Rat.intCast_le_intCast.mpr (by omega)
  simpa [Rat.add_mul] using Rat.mul_le_mul_of_nonneg_right hcast (Rat.le_of_lt (binaryScale_pos e))

/-- **Source:** Russinoff, Chapter 4, Lemma 4.9.
**Statement:** Widening the significand preserves exactness.
**Proof:** Widening subdivides each previous grid step into an integer power of two smaller steps.
**Formalization:** Translate exactness into an integer-multiple witness and scale the witness. -/
theorem precisionExact_mono (x : Rat) {p q : Nat} (h : p ≤ q) (hx : precisionExact x p) :
    precisionExact x q := by
  apply (trunc_onGrid_iff ..).mpr
  exact grid_refine ((trunc_onGrid_iff ..).mp hx) (by unfold unitExponent; omega)

/-- **Source:** Russinoff, Chapter 4, Def. 4.3.
**Definition:** Advance by one local grid step.
**Rationale:** The next point of the current grid is one grid step above the input.
**Formalization:** Compute the local step from a signed exponent. -/
def nextPositive (x : Rat) (p : Nat) : Rat := x + binaryScale (unitExponent x p)

/-- **Source:** Russinoff, Chapter 4, Def. 4.4.
**Definition:** Step down in the preceding exponent interval at a power of two.
**Rationale:** Crossing a power-of-two boundary halves the preceding grid spacing.
**Formalization:** Choose the spacing using equality with the lower endpoint of the current exponent interval. -/
def previousPositive (x : Rat) (p : Nat) : Rat :=
  x - binaryScale (if x = binaryScale (binaryExponent x) then unitExponent x p - 1 else unitExponent x p)

/-- **Source:** Russinoff, Chapter 4, Lemma 4.18.
**Statement:** Every larger p-exact positive value is at least the computed successor.
**Proof:** Both numbers lie on the finer grid at the smaller exponent, and distinct indices differ by at least one.
**Formalization:** Prove exponent monotonicity and compare integer indices. -/
theorem nextPositive_le (x y : Rat) (p : Nat) (hx : 0 < x) (hxy : x < y)
    (ex : precisionExact x p) (ey : precisionExact y p) : nextPositive x p ≤ y := by
  have h := exponent_mono hx (Rat.le_of_lt hxy)
  exact grid_spacing ((trunc_onGrid_iff ..).mp ex)
    (grid_refine ((trunc_onGrid_iff ..).mp ey) (by unfold unitExponent; omega)) hxy

private theorem power_exponent (e : Int) : binaryExponent (binaryScale e) = e := by
  apply exponent_of_interval (binaryScale_pos _) Rat.le_refl
  rw [scale_double]
  have := binaryScale_pos e
  grind

private theorem power_exact (e : Int) (p : Nat) (hp : 0 < p) : precisionExact (binaryScale e) p := by
  apply (trunc_onGrid_iff ..).mpr
  apply power_onGrid
  unfold unitExponent
  rw [power_exponent]
  omega

/-- **Source:** Russinoff, Chapter 4, Lemma 4.17.
**Statement:** Advancing a positive exact value yields another p-exact value, including at an exponent change.
**Proof:** The next point either stays on the same grid or reaches the next power of two.
**Formalization:** Bound it by the upper endpoint and prove exactness in both cases. -/
theorem nextPositive_exact (x : Rat) (p : Nat) (hx : 0 < x) (hp : 0 < p) (ex : precisionExact x p) :
    precisionExact (nextPositive x p) p := by
  let e := binaryExponent x
  obtain ⟨hl, hu⟩ := binaryExponent_bounds x (Rat.ne_of_gt hx)
  rw [Rat.abs_of_nonneg (Rat.le_of_lt hx)] at hl hu
  have hbound := nextPositive_le x (binaryScale (e+1)) p hx hu ex (power_exact _ p hp)
  by_cases heq : nextPositive x p = binaryScale (e+1)
  · rw [heq]
    exact power_exact _ p hp
  · have hs : x < nextPositive x p := by
      have := binaryScale_pos (unitExponent x p)
      unfold nextPositive
      grind
    have hn := exponent_of_interval (by grind : 0 < nextPositive x p) (Rat.le_trans hl (Rat.le_of_lt hs))
      (Rat.lt_of_le_of_ne hbound heq)
    apply (trunc_onGrid_iff ..).mpr
    change onGrid (nextPositive x p) (binaryExponent (nextPositive x p) + 1 - p)
    rw [hn]
    exact grid_add_step ((trunc_onGrid_iff ..).mp ex)

/-- **Source:** Russinoff, Chapter 4, Lemmas 4.20–4.21.
**Statement:** The computed predecessor is positive and p-exact and its successor is x.
**Proof:** At the lower endpoint use the preceding interval. Inside the current interval use the same grid.
**Formalization:** Establish the predecessor exponent, keep an integer index, then undo the step. -/
theorem previousPositive_correct (x : Rat) (p : Nat) (hx : 0 < x) (hp : 0 < p) (ex : precisionExact x p) :
    0 < previousPositive x p ∧ precisionExact (previousPositive x p) p ∧
      nextPositive (previousPositive x p) p = x := by
  let e := binaryExponent x
  let u := unitExponent x p
  obtain ⟨hl, hu⟩ := binaryExponent_bounds x (Rat.ne_of_gt hx)
  rw [Rat.abs_of_nonneg (Rat.le_of_lt hx)] at hl hu
  have he : u ≤ e := by dsimp [u, unitExponent, e]; omega
  by_cases hb : x = binaryScale e
  · have hs : previousPositive x p = x - binaryScale (u-1) := by
      unfold previousPositive
      rw [ite_eq_left hb]
    have hd : binaryScale e = binaryScale (e-1) * 2 := by
      have := scale_double (e-1)
      simpa using this
    have hsize := binaryScale_le (u-1) (e-1) (by omega)
    have lower : binaryScale (e-1) ≤ previousPositive x p := by
      rw [hs]
      grind
    have upper : previousPositive x p < binaryScale ((e-1)+1) := by
      have := binaryScale_pos (u-1)
      simp only [Int.sub_add_cancel, hs]
      grind
    have hpos : 0 < previousPositive x p := by have := binaryScale_pos (e-1); grind
    have hprev := exponent_of_interval hpos lower upper
    have hunit : unitExponent (previousPositive x p) p = u-1 := by
      unfold unitExponent
      rw [hprev]
      dsimp [u, unitExponent, e]
      omega
    refine ⟨hpos, (trunc_onGrid_iff ..).mpr ?_, ?_⟩
    · rw [hunit, hs, hb]
      exact grid_sub_step (power_onGrid _ _ (by omega))
    · rw [nextPositive, hunit, hs]
      grind
  · have hs : previousPositive x p = x - binaryScale u := by
      unfold previousPositive
      rw [ite_eq_right hb]
    have hbase := grid_spacing (power_onGrid e u he) ((trunc_onGrid_iff ..).mp ex)
      (Rat.lt_of_le_of_ne hl (Ne.symm hb))
    have lower : binaryScale e ≤ previousPositive x p := by rw [hs]; grind
    have upper : previousPositive x p < binaryScale (e+1) := by
      have := binaryScale_pos u
      rw [hs]
      change x < binaryScale (e+1) at hu
      grind
    have hpos : 0 < previousPositive x p := by have := binaryScale_pos e; grind
    have hprev := exponent_of_interval hpos lower upper
    have hunit : unitExponent (previousPositive x p) p = u := by
      unfold unitExponent
      rw [hprev]
      rfl
    refine ⟨hpos, (trunc_onGrid_iff ..).mpr ?_, ?_⟩
    · rw [hunit, hs]
      exact grid_sub_step ((trunc_onGrid_iff ..).mp ex)
    · rw [nextPositive, hunit, hs]
      grind

/-- **Source:** Russinoff, Chapter 4, §4.2.
**Statement:** Every smaller positive p-exact value is at most the computed predecessor.
**Proof:** Any point strictly above the predecessor is at least its successor, which equals the input.
**Formalization:** Apply the successor bound to the two positive exact values. -/
theorem le_previousPositive (x y : Rat) (p : Nat) (hy : 0 < y) (hxy : y < x) (hp : 0 < p)
    (ex : precisionExact x p) (ey : precisionExact y p) : y ≤ previousPositive x p := by
  obtain ⟨hpos, hprev, hnext⟩ := previousPositive_correct x p (by grind) hp ex
  by_cases h : previousPositive x p < y
  · have bound := nextPositive_le _ _ p hpos h hprev ey
    grind
  · exact Rat.not_lt.mp h

end FormalArithmetic.Float
