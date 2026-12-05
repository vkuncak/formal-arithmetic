import FormalArithmetic.Div.FMA
import FormalArithmetic.Div.SeedBounds

namespace FormalArithmetic.Div

open FormalArithmetic.Float

/-!
# Accuracy of the rounded reciprocal seed

The table has to deliver its promised accuracy *after* the polynomial
has been rounded to a machine word. For each normalized 24-bit
denominator, the index and its low 16-bit offset select an integer
certificate. That certificate puts the exact polynomial strictly
between $1/2$ and $1$. Here nearest-even uses spacing $2^{-24}$ and
changes the value by at most $2^{-25}$. The certificate reserves this
much error before rounding.

For example, the table begins a little below 1 at denominator 1.
That exact polynomial is within half a step of 1 and the rounded seed
is 1. At all other denominators the same argument uses the coefficient
certificate for the selected interval.

## Allow for the rounding at the end of the lookup

A binade is the interval of values between one power of two and the
next. Once the exact polynomial is known to lie between $1/2$ and 1,
a 24-bit nearest-even round has a known absolute error budget. Its
effect on $1-by$ is at most $b$ times that budget. The certificate
reserves this much on both sides of the admissible relative error.
A row therefore has to satisfy the bound with enough margin for its
output to round either way.

`nearestGrid_error_nonneg` establishes the half-step bound on an
ordinary nonnegative grid. `rcp24_correct` applies the scaled
certificate and this rounding argument for Russinoff Lemma 11.1. It
provides both the range $1/2<y_0\leq1$ and the relative error
bound $|1-by_0|<2^{-23}$ for an exact 24-bit denominator in $[1,2)$.
-/

/-- **Source:** Russinoff, Chapter 6, §6.3, nearest-even error on a positive grid.
**Statement:** For a nonnegative input, nearest-even rounding changes its value
by at most half the grid spacing in either direction.
**Proof:** The guard threshold selects the closer endpoint, and both endpoints
are within half a step at the midpoint.
**Formalization:** Use exact floor and compare the fractional tail to one half. -/
theorem nearestGrid_error_nonneg (step x : Rat) (hs : 0 < step) (hx : 0 ≤ x) :
    let y := (roundGrid .nearestEven step x).value
    (-(1 / 2 : Rat) * step ≤ y - x ∧ y - x ≤ (1 / 2 : Rat) * step) := by
  let scaled := x / step
  let index := scaled.floor
  let tail := scaled - (index : Rat)
  let inc := roundIncrement .nearestEven false (decide (index % 2 = 1))
    (guardSticky tail).1 (guardSticky tail).2
  have hscaled : scaled * step = x := Rat.div_mul_cancel (Rat.ne_of_gt hs)
  have ht0 : 0 ≤ tail := (Rat.le_iff_sub_nonneg _ _).mp (Rat.floor_le scaled)
  have ht1 : tail < 1 := by
    apply Rat.sub_lt_iff.mpr
    rw [Rat.add_comm]
    simpa only [index, Rat.intCast_add, Rat.intCast_one] using Rat.lt_floor_add_one scaled
  have hy : (roundGrid .nearestEven step x).value =
      ((index + (inc.toNat : Nat) : Int) : Rat) * step := by
    simp only [roundGrid, Rat.not_lt.mpr hx, decide_false, Bool.false_eq_true, ↓reduceIte, inc, tail, index, scaled]
  have hi : inc =
      (decide ((1 / 2 : Rat) < tail) ||
        (decide (tail = (1 / 2 : Rat)) && decide (index % 2 = 1))) :=
    roundIncrement_exact .nearestEven false _ _
  have herr : (roundGrid .nearestEven step x).value - x =
      ((inc.toNat : Rat) - tail) * step := by
    rw [hy, ← hscaled]
    simp only [Rat.intCast_add, Rat.intCast_natCast]
    dsimp only [tail]
    grind
  change -(1 / 2 : Rat) * step ≤ (roundGrid .nearestEven step x).value - x ∧
    (roundGrid .nearestEven step x).value - x ≤ (1 / 2 : Rat) * step
  rw [herr]
  have hs' := Rat.le_of_lt hs
  cases h : inc with
  | false =>
    have htail : tail ≤ (1 / 2 : Rat) := by
      apply Rat.not_lt.mp
      intro hlt
      simp [h, hlt] at hi
    simp only [Bool.toNat_false]
    constructor <;> apply Rat.mul_le_mul_of_nonneg_right _ hs' <;> grind
  | true =>
    have htail : (1 / 2 : Rat) ≤ tail := by
      apply Rat.not_lt.mp
      intro hlt
      have hn := Rat.not_lt.mpr (Rat.le_of_lt hlt)
      have hn' := Rat.ne_of_lt hlt
      simp [h, hn, hn'] at hi
    have hhalf : (1 / 2 : Rat) + (1 / 2 : Rat) = 1 := by decide +kernel
    simp only [Bool.toNat_true]
    constructor <;> apply Rat.mul_le_mul_of_nonneg_right _ hs' <;> grind


private def denominator (i : Fin 128) (j : Nat) : Rat :=
  ((2^23 : Rat) + (2^16 : Rat) * (i.val : Rat) + (j : Rat)) / 2^23

private theorem denominator_parts (i : Fin 128) (j : Nat) (hj : j < 2^16) :
    let b := denominator i j
    1 ≤ b ∧ b < 2 ∧ reciprocalIndex b = i.val ∧
      b - (1 + (i.val : Rat) / 128) = (j : Rat) / 2^23 := by
  have hi : (i.val : Rat) < 128 := Rat.natCast_lt_natCast.mpr i.isLt
  have hJ : (j : Rat) < 65536 := Rat.natCast_lt_natCast.mpr hj
  have hi0 : 0 ≤ (i.val : Rat) := Rat.natCast_nonneg
  have hj0 : 0 ≤ (j : Rat) := Rat.natCast_nonneg
  let b := denominator i j
  have he : b = 1 + (i.val : Rat) / 128 + (j : Rat) / 2^23 := by
    unfold b denominator
    simp only [Rat.div_def]
    have hv : (2^16 : Rat) * (2^23 : Rat)⁻¹ = (128 : Rat)⁻¹ := by decide +kernel
    have hw : (2^23 : Rat) * (2^23 : Rat)⁻¹ = 1 := by decide +kernel
    grind
  have hj1 : (j : Rat) / 2^23 < 1 / 128 := by
    apply (Rat.div_lt_iff (by decide +kernel)).mpr
    rw [show (1 / 128 : Rat) * 2^23 = 65536 by decide +kernel]
    exact hJ
  have hj0' : 0 ≤ (j : Rat) / 2^23 := by rw [Rat.div_def]; exact Rat.mul_nonneg hj0 (by decide +kernel)
  have hidx : 128 * (b - 1) = (i.val : Rat) + ((j : Rat) / 65536) := by
    rw [he]
    simp only [Rat.div_def]
    have ha : (128 : Rat) * (128 : Rat)⁻¹ = 1 := by decide +kernel
    have hb : (128 : Rat) * (2^23 : Rat)⁻¹ = (65536 : Rat)⁻¹ := by decide +kernel
    grind
  have hint : 0 ≤ (j : Rat) / 65536 := by rw [Rat.div_def]; exact Rat.mul_nonneg hj0 (by decide +kernel)
  have hint' : (j : Rat) / 65536 < 1 := by
    apply (Rat.div_lt_iff (by decide +kernel)).mpr
    rwa [Rat.one_mul]
  have hb0 : 1 ≤ b := by
    have : 0 ≤ (i.val : Rat) / 128 := by rw [Rat.div_def]; exact Rat.mul_nonneg hi0 (by decide +kernel)
    grind
  have hb1 : b < 2 := by
    have h' : (i.val : Rat) + (j : Rat) / 65536 < 128 := by
      have hin : (i.val : Rat) ≤ 127 := Rat.natCast_le_natCast.mpr (by omega : i.val ≤ 127)
      grind
    rw [← hidx] at h'
    grind
  have hindex : reciprocalIndex b = (i.val : Int) := by
    unfold reciprocalIndex
    have hidx' : 128 * (b - 1) = (j : Rat) / 65536 + ((i.val : Int) : Rat) := by
      simpa only [Rat.intCast_natCast, Rat.add_comm] using hidx
    change (128 * (b - 1)).floor = (i.val : Int)
    rw [hidx', Rat.floor_add_intCast]
    have hz : ((j : Rat) / 65536).floor = 0 := by
      have h0 : 0 ≤ ((j : Rat) / 65536).floor := Rat.le_floor_iff.mpr hint
      have h1 : ((j : Rat) / 65536).floor < 1 := Rat.floor_lt_iff.mpr hint'
      omega
    rw [hz, Int.zero_add]
  exact ⟨hb0, hb1, hindex, by grind⟩

set_option maxRecDepth 4096 in
private theorem exactSeed_fromDigits (i : Fin 128) (j : Nat) (hj : j < 2^16) :
    reciprocalSeedExact (denominator i j) = (seedNumerator i j : Rat) / 2^58 := by
  obtain ⟨hb0, hb1, hi, hj'⟩ := denominator_parts i j hj
  unfold reciprocalSeedExact
  rw [dite_eq_left ⟨hb0, hb1⟩]
  dsimp only
  have hrow :
      (⟨(reciprocalIndex (denominator i j)).toNat, by
        have h := reciprocalIndex_bounds (denominator i j) hb0 hb1
        omega⟩ : Fin 128) = i := by
    apply Fin.ext
    change (reciprocalIndex (denominator i j)).toNat = i.val
    rw [hi, Int.toNat_natCast]
  have hoff : denominator i j - (1 + (reciprocalIndex (denominator i j) : Rat) / 128) =
      (j : Rat) / 2^23 := by
    rw [hi, Rat.intCast_natCast, hj']
  exact (congr (congrArg reciprocalPolynomial hrow) hoff).trans (reciprocalPolynomial_scaled i j)


private theorem unroundedSeed_error (B n : Int)
    (nlo : 2^57 + 2^33 < n) (nhi : n < 2^58)
    (elo : -(2^58 - B * 2^33) < 2^81 - B * n)
    (ehi : 2^81 - B * n < 2^58 - B * 2^33) :
    let b := (B : Rat) / 2^23
    let x := (n : Rat) / 2^58
    let slack := (1 / 2^23 : Rat) - b / 2^25
    ((1/2 + 1/2^25 : Rat) < x ∧ x < 1 ∧ -slack < 1 - b*x ∧ 1 - b*x < slack) := by
  let b := (B : Rat) / 2^23
  let x := (n : Rat) / 2^58
  let slack := (1 / 2^23 : Rat) - b / 2^25
  have h58 : 0 < (2^58 : Rat) := by decide +kernel
  have h81 : 0 < (2^81 : Rat) := by decide +kernel
  have hs : slack * (2^81 : Rat) = ((2^58 - B * 2^33 : Int) : Rat) := by
    dsimp only [slack, b]
    simp only [Rat.div_def, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat]
    have ha : (1 : Rat) * (2^23 : Rat)⁻¹ * (2^81 : Rat) = 2^58 := by decide +kernel
    have hb : (2^23 : Rat)⁻¹ * (2^25 : Rat)⁻¹ * (2^81 : Rat) = 2^33 := by decide +kernel
    grind
  have he : (1 - b*x) * (2^81 : Rat) = ((2^81 - B * n : Int) : Rat) := by
    dsimp only [b, x]
    simp only [Rat.div_def, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat]
    have hu : (2^23 : Rat)⁻¹ * (2^58 : Rat)⁻¹ * (2^81 : Rat) = 1 := by decide +kernel
    grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (Rat.lt_div_iff h58).mpr
    rw [show ((1/2 + 1/2^25 : Rat) * 2^58) = ((2^57 + 2^33 : Int) : Rat) by decide +kernel]
    exact Rat.intCast_lt_intCast.mpr nlo
  · apply (Rat.div_lt_iff h58).mpr
    rw [show (1 : Rat) * 2^58 = ((2^58 : Int) : Rat) by decide +kernel]
    exact Rat.intCast_lt_intCast.mpr nhi
  · apply (Rat.mul_lt_mul_right h81).mp
    rw [Rat.neg_mul, hs, he, ← Rat.intCast_neg]
    exact Rat.intCast_lt_intCast.mpr elo
  · apply (Rat.mul_lt_mul_right h81).mp
    rw [he, hs]
    exact Rat.intCast_lt_intCast.mpr ehi

private theorem half_binade_round (x : Rat) (hlo : (1/2 + 1/2^25 : Rat) < x) (hhi : x < 1) :
    let y := (roundPrecision .nearestEven 24 x).value
    ((1/2 : Rat) < y ∧ y ≤ 1 ∧ -(1/2^25 : Rat) ≤ y - x ∧ y - x ≤ (1/2^25 : Rat)) := by
  have hh : (0 : Rat) < 1/2 := by decide +kernel
  have hp : 0 < x := by grind
  have he : binaryExponent x = -1 := by
    apply exponent_of_interval hp
    · rw [show binaryScale (-1) = (1/2 : Rat) by decide +kernel]
      grind
    · rwa [show (-1 : Int) + 1 = 0 by decide, show binaryScale 0 = 1 by decide +kernel]
  have hstep : binaryScale (binaryExponent x + 1 - 24) = (1/2^24 : Rat) := by
    rw [he]
    decide +kernel
  unfold roundPrecision
  rw [hstep]
  let step := (1/2^24 : Rat)
  let y := (roundGrid .nearestEven step x).value
  have hpos : 0 < step := by decide +kernel
  have herr := nearestGrid_error_nonneg step x hpos (Rat.le_of_lt hp)
  dsimp only at herr
  rw [show -(1/2 : Rat) * step = -(1/2^25 : Rat) by decide +kernel,
    show (1/2 : Rat) * step = (1/2^25 : Rat) by decide +kernel] at herr
  have hn := Rat.not_lt.mpr (Rat.le_of_lt hp)
  have hEnds := roundGrid_endpoints .nearestEven step x
  simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte] at hEnds
  let k := (x / step).floor
  have hK : k < 2^24 := Rat.floor_lt_iff.mpr (by
    apply (Rat.div_lt_iff hpos).mpr
    rw [show (((2^24 : Int) : Rat) * step) = 1 by decide +kernel]
    exact hhi)
  have h0 : (k : Rat) * step ≤ 1 := by
    rw [← show ((2^24 : Int) : Rat) * step = 1 by decide +kernel]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega))
      (Rat.le_of_lt hpos)
  have h1 : ((k + 1 : Int) : Rat) * step ≤ 1 := by
    rw [← show ((2^24 : Int) : Rat) * step = 1 by decide +kernel]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega))
      (Rat.le_of_lt hpos)
  have hy1 : y ≤ 1 := by rcases hEnds with h | h <;> change y = _ at h <;> rwa [h]
  exact ⟨by change (1/2 : Rat) < y; grind, hy1, herr⟩

private theorem roundedSeed_digits (i : Fin 128) (j : Nat) (hj : j < 2^16) :
    let b := denominator i j
    let y := rcp24 b
    ((1/2 : Rat) < y ∧ y ≤ 1 ∧ (1 - b*y).abs < (1/2^23 : Rat)) := by
  let B : Int := 2^23 + 2^16*(i.val : Int) + (j : Int)
  let b := denominator i j
  let x := reciprocalSeedExact b
  have hcast : b = (B : Rat) / 2^23 := by
    simp only [b, B, denominator, Rat.intCast_add, Rat.intCast_mul,
      Rat.intCast_pow, Rat.intCast_natCast, Rat.intCast_ofNat]
  obtain ⟨hn0, hn1, he0, he1⟩ := seedNumerator_bounds i j hj
  have hx := exactSeed_fromDigits i j hj
  change x = _ at hx
  have raw := unroundedSeed_error B (seedNumerator i j) hn0 hn1 he0 he1
  dsimp only at raw
  rw [← hcast, ← hx] at raw
  obtain ⟨hl, hu, herr0, herr1⟩ := raw
  have r := half_binade_round x hl hu
  dsimp only at r
  change (1/2 : Rat) < rcp24 b ∧ rcp24 b ≤ 1 ∧ _ at r
  obtain ⟨hy0, hy1, hr0, hr1⟩ := r
  have hb : 0 ≤ b := by
    have hd := (denominator_parts i j hj).1
    change (1 : Rat) ≤ b at hd
    grind
  change -(1/2^25 : Rat) ≤ rcp24 b - x at hr0
  change rcp24 b - x ≤ (1/2^25 : Rat) at hr1
  have hprod0 := Rat.mul_le_mul_of_nonneg_left hr0 hb
  have hprod1 := Rat.mul_le_mul_of_nonneg_left hr1 hb
  have hd : b / (2^25 : Rat) = b * (1/2^25 : Rat) := by
    simp only [Rat.div_def, Rat.one_mul]
  rw [hd] at herr0 herr1
  have hmul : b * (rcp24 b - x) = b * rcp24 b - b * x := by grind
  rw [Rat.mul_neg, hmul] at hprod0
  rw [hmul] at hprod1
  refine ⟨hy0, hy1, ?_⟩
  change (1 - b * rcp24 b).abs < (1/2^23 : Rat)
  by_cases hp : 0 ≤ 1 - b * rcp24 b
  · rw [Rat.abs_of_nonneg hp]
    grind
  · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp hp))]
    grind


private theorem normalizedDigits (b : Rat) (hlo : 1 ≤ b) (hhi : b < 2)
    (hx : precisionExact b 24) :
    ∃ (i : Fin 128) (j : Nat), j < 2^16 ∧ b = denominator i j := by
  have hp : 0 < b := by grind
  have he : binaryExponent b = 0 := by
    exact exponent_of_interval hp hlo hhi
  have hu : unitExponent b 24 = -23 := by
    unfold unitExponent
    omega
  obtain ⟨k, hk⟩ := (precisionExact_iff_grid b 24).mp hx
  rw [hu, show binaryScale (-23) = (1/2^23 : Rat) by decide +kernel] at hk
  have h23 : (0 : Rat) < 2^23 := by decide +kernel
  have hs : (1/2^23 : Rat) * 2^23 = 1 := by decide +kernel
  have hk0 : (2^23 : Int) ≤ k := by
    apply Rat.intCast_le_intCast.mp
    have h := Rat.mul_le_mul_of_nonneg_right hlo (Rat.le_of_lt h23)
    rw [Rat.one_mul, hk, Rat.mul_assoc, hs, Rat.mul_one] at h
    simpa only [Rat.intCast_pow, Rat.intCast_ofNat] using h
  have hk1 : k < (2^24 : Int) := by
    apply Rat.intCast_lt_intCast.mp
    have h := Rat.mul_lt_mul_of_pos_right hhi h23
    rw [hk, Rat.mul_assoc, hs, Rat.mul_one] at h
    simpa only [show (2 : Rat) * 2^23 = 2^24 by decide +kernel,
      Rat.intCast_pow, Rat.intCast_ofNat] using h
  let r := (k - 2^23).toNat
  let i : Fin 128 := ⟨r / 65536, by dsimp [r]; omega⟩
  let j := r % 65536
  have hj : j < 2^16 := by dsimp [j]; omega
  have hc : k = (2^23 : Int) + (2^16 : Int) * (i.val : Int) + (j : Int) := by
    dsimp [r, i, j]
    omega
  refine ⟨i, j, hj, ?_⟩
  rw [hk, hc, denominator]
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_natCast, Rat.intCast_ofNat,
    Rat.div_def, Rat.one_mul]

/-- **Source:** Russinoff, Chapter 11, §11.1, Lemma 11.1.
**Statement:** On normalized 24-bit inputs, the rounded seed is greater than
one half and at most one. Its product with the denominator differs from one
by strictly less than two to the power minus 23.
**Proof:** Decompose the denominator into its table row and low bits, then
combine the polynomial error certificate with the maximum nearest-even error.
**Formalization:** All rows and endpoints are checked with exact integers.
The theorem quantifies over rational inputs with the book's precision predicate. -/
theorem rcp24_correct (b : Rat) (hlo : 1 ≤ b) (hhi : b < 2)
    (hx : precisionExact b 24) :
    (1/2 : Rat) < rcp24 b ∧ rcp24 b ≤ 1 ∧ (1 - b * rcp24 b).abs < (1/2^23 : Rat) := by
  obtain ⟨i, j, hj, he⟩ := normalizedDigits b hlo hhi hx
  rw [he]
  exact roundedSeed_digits i j hj

end FormalArithmetic.Div
