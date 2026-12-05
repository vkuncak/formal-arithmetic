import FormalArithmetic.Div.ReciprocalSeed

/-!
# Integer certificates for the reciprocal table

Testing a polynomial at each table address says little about the
denominators *between* addresses. Each of the 128 rows serves
$2^{16}$ possible 24-bit inputs. Write a normalized denominator as
$b=(2^{23}+2^{16}i+j)/2^{23}$ with row $i$ and within-row offset $j$.
Using the stored coefficient magnitudes, the exact seed numerator over
$2^{58}$ is $N=2^{31}C_0'-2^{18}jC_1'+j^2C_2'$. Write
$B=2^{23}+2^{16}i+j$ for the denominator’s integer significand.

Two inequalities put the seed more than half a rounding step above $1/2$
and strictly below $1$.
The other two bound the unrounded error numerator
$2^{81}-BN$ on either side. The bounds leave a margin of $B2^{33}$
for rounding the seed by up to $2^{-25}$.

Each left-hand side, after moving the other side to zero, is a cubic
polynomial in $j$. To certify positivity on an interval, express the
cubic as a sum of products of nonnegative powers of $j$ and $h-j$,
where $h$ is the right endpoint. Checking all four coefficients is
sufficient. This reduces more than eight million input values to four
small coefficient checks per inequality and table row.

## What one row certificate proves

The polynomial returned by `reciprocalPolynomial_scaled` is $N/2^{58}$.
Multiplying by $b=B/2^{23}$ puts the relative error $1-bN/2^{58}$
over the common denominator $2^{81}$. Thus the signed integer
$2^{81}-BN$ measures the error, and subtracting a rounding budget from
the allowed margin leaves an integer inequality to certify.

For one row, $j=0$ is its left edge and $j=65535$ is its last actual
24-bit input. The four coefficient checks work because the interval
basis uses nonnegative weights all the way across that range. At an
endpoint only one basis term survives, and in the interior the
terms give a positive sum. This also covers values between any
sampled points without needing a separate list of low-bit inputs.

`seedNumerator_bounds` gives the range and error inequalities for
every applicable row and offset in Russinoff §11.1. The next stage
uses these inequalities to prove Lemma 11.1 for the rounded table.
-/

namespace FormalArithmetic.Div

private structure Cubic where
  constant : Int
  linear : Int
  quadratic : Int
  cubic : Int

private def Cubic.eval (p : Cubic) (t : Int) : Int :=
  p.constant + p.linear * t + p.quadratic * t^2 + p.cubic * t^3

private def Cubic.positiveCoefficients (p : Cubic) (h : Int) : Prop :=
  0 < 3 * p.constant ∧
  0 < 3 * p.constant + p.linear * h ∧
  0 < 3 * p.constant + 2 * p.linear * h + p.quadratic * h^2 ∧
  0 < 3 * p.eval h

private instance (p : Cubic) (h : Int) : Decidable (p.positiveCoefficients h) := by
  unfold Cubic.positiveCoefficients
  infer_instance

private theorem Cubic.eval_pos (p : Cubic) (h t : Int) (hh : 0 < h)
    (ht : 0 ≤ t) (hle : t ≤ h) (cert : p.positiveCoefficients h) : 0 < p.eval t := by
  rcases cert with ⟨c0, c1, c2, c3⟩
  have hg : 0 ≤ h - t := by omega
  have hpoly :
      3 * h^3 * p.eval t =
        (3 * p.constant) * (h-t)^3 +
        3 * (3 * p.constant + p.linear*h) * (h-t)^2 * t +
        3 * (3 * p.constant + 2*p.linear*h + p.quadratic*h^2) * (h-t) * t^2 +
        (3 * p.eval h) * t^3 := by
    unfold Cubic.eval
    grind
  have h0 := Int.mul_nonneg (Int.le_of_lt c0) (Int.pow_nonneg (m := 3) hg)
  have h1 : 0 ≤ 3 * (3 * p.constant + p.linear*h) * (h-t)^2 * t :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt c1))
      (Int.pow_nonneg hg)) ht
  have h2 : 0 ≤ 3 * (3 * p.constant + 2*p.linear*h + p.quadratic*h^2) * (h-t) * t^2 :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt c2)) hg)
      (Int.pow_nonneg ht)
  have h3 := Int.mul_nonneg (Int.le_of_lt c3) (Int.pow_nonneg (m := 3) ht)
  have hp : 0 < 3 * h^3 * p.eval t := by
    rw [hpoly]
    by_cases he : t = h
    · have hd : 0 < t := by omega
      have h3' := Int.mul_pos c3 (Int.pow_pos (m := 3) hd)
      omega
    · have hd : 0 < h - t := by omega
      have h0' := Int.mul_pos c0 (Int.pow_pos (m := 3) hd)
      omega
  exact Int.pos_of_mul_pos_right hp (Int.mul_pos (by decide) (Int.pow_pos hh))

private def seedCoefficients (i : Fin 128) : Int × Int × Int :=
  let (a, b, c) := reciprocalCoefficients i
  ((a : Int) * 2^31, -(b : Int) * 2^18, c)

/-- **Source:** Russinoff, Chapter 11, §11.1, Definition 11.1 and Figs. 11.1–11.3.
**Definition:** Evaluate the exact table seed numerator for a 24-bit grid offset.
**Rationale:** A shared denominator of two to the power 58 clears the
denominators of all three terms.
**Formalization:** Uses integer multiplication and addition. The scaling
for the linear coefficient incorporates its negative sign. -/
def seedNumerator (i : Fin 128) (j : Nat) : Int :=
  let (a, b, c) := seedCoefficients i
  a + b*j + c*(j : Int)^2

private def inputBase (i : Fin 128) : Int := 2^23 + 2^16*(i.val : Int)

private def seedPolynomials (i : Fin 128) : Cubic × Cubic × Cubic × Cubic :=
  let (a, b, c) := seedCoefficients i
  let x := inputBase i
  ( ⟨a - (2^57 + 2^33), b, c, 0⟩
  , ⟨2^58 - a, -b, -c, 0⟩
  , ⟨2^58 - x * 2^33 + 2^81 - x * a, -2^33 - (a+x*b), -(b+x*c), -c⟩
  , ⟨2^58 - x * 2^33 - 2^81 + x * a, -2^33 + (a+x*b), b+x*c, c⟩ )

private def seedRowPass (row : Nat) : Bool :=
  let (lo, hi, loError, hiError) := seedPolynomials (Fin.ofNat 128 row)
  decide (lo.positiveCoefficients 65535 ∧ hi.positiveCoefficients 65535 ∧
    loError.positiveCoefficients 65535 ∧ hiError.positiveCoefficients 65535)

set_option maxRecDepth 8192 in
private theorem seedTablePass : (List.range 128).all seedRowPass = true := by
  decide +kernel

private theorem seedRow_valid (i : Fin 128) :
    let (lo, hi, loError, hiError) := seedPolynomials i
    lo.positiveCoefficients 65535 ∧ hi.positiveCoefficients 65535 ∧
      loError.positiveCoefficients 65535 ∧ hiError.positiveCoefficients 65535 := by
  have h := List.all_eq_true.mp seedTablePass i.val (List.mem_range.mpr i.isLt)
  have idx : Fin.ofNat 128 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [seedRowPass, idx, decide_eq_true_eq] using h

/-- **Source:** Russinoff, Chapter 11, §11.1, exact polynomial preceding Lemma 11.1.
**Statement:** Throughout each 24-bit table interval the exact seed is between
one half plus half a rounding step and one. Its scaled product error leaves room for a half unit of the
24-bit rounding grid.
**Proof:** Check all four cubic coefficients at each of the 128 rows, then use
the nonnegative interval basis for every possible low digit.
**Formalization:** All four bounds are over integers. The seed numerator has
denominator two to the power 58 and the input numerator has denominator two
to the power 23. -/
theorem seedNumerator_bounds (i : Fin 128) (j : Nat) (hj : j < 2^16) :
    let n := seedNumerator i j
    let b := 2^23 + 2^16*(i.val : Int) + (j : Int)
    2^57 + 2^33 < n ∧ n < 2^58 ∧
      -(2^58 - b * 2^33) < 2^81 - b * n ∧ 2^81 - b * n < 2^58 - b * 2^33 := by
  have h := seedRow_valid i
  have hJ : (j : Int) ≤ 65535 := by omega
  have hz : 0 ≤ (j : Int) := Int.natCast_nonneg j
  have hh : (0 : Int) < 65535 := by decide
  rcases hs : seedPolynomials i with ⟨lo, hi, loError, hiError⟩
  rw [hs] at h
  rcases h with ⟨hl, hu, he1, he2⟩
  have hl' := lo.eval_pos 65535 j hh hz hJ hl
  have hu' := hi.eval_pos 65535 j hh hz hJ hu
  have he1' := loError.eval_pos 65535 j hh hz hJ he1
  have he2' := hiError.eval_pos 65535 j hh hz hJ he2
  simp only [seedPolynomials] at hs
  rcases hcs : seedCoefficients i with ⟨a, c1, c2⟩
  simp only [hcs, Prod.mk.injEq] at hs
  rcases hs with ⟨rfl, rfl, rfl, rfl⟩
  simp only [Cubic.eval, Int.zero_mul, Int.add_zero] at hl' hu' he1' he2'
  simp only [seedNumerator, hcs]
  dsimp [inputBase] at he1' he2'
  grind

/-- **Source:** Russinoff, Chapter 11, §11.1, Definition 11.1.
**Statement:** The scaled numerator gives exactly the table polynomial
at a 24-bit grid offset.
**Proof:** Clear the three powers of two in the coefficient scales.
**Formalization:** The equality is over exact rationals. -/
theorem reciprocalPolynomial_scaled (i : Fin 128) (j : Nat) :
    reciprocalPolynomial i ((j : Rat) / 2^23) = (seedNumerator i j : Rat) / 2^58 := by
  rcases h : reciprocalCoefficients i with ⟨a, b, c⟩
  simp only [reciprocalPolynomial, seedNumerator, seedCoefficients, h, Rat.intCast_add,
    Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_neg, Rat.intCast_natCast, Rat.intCast_ofNat]
  simp only [Rat.div_def]
  have hc0 : (2^31 : Rat) * (2^58 : Rat)⁻¹ = (2^27 : Rat)⁻¹ := by decide +kernel
  have hc1 : (2^18 : Rat) * (2^58 : Rat)⁻¹ = (2^17 : Rat)⁻¹ * (2^23 : Rat)⁻¹ :=
    by decide +kernel
  have hc2 : (2^58 : Rat)⁻¹ = (2^12 : Rat)⁻¹ * ((2^23 : Rat)⁻¹)^2 :=
    by decide +kernel
  grind

end FormalArithmetic.Div
