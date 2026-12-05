import FormalArithmetic.Datapath.Normalize64
import FormalArithmetic.Float.ExactGrid
import FormalArithmetic.Float.WordRounding

/-!
# Bounded significand alignment for binary64 addition

The exponent gap tells the adder what it can afford to discard. Close,
opposite-sign operands may expose almost any low bit by cancellation.
Widely separated operands can cancel only a few leading bits, yet a
discarded fraction can still change a borrow. Start with prepared
magnitudes, the sign of the larger one and the distance between their
effective exponents.
Each 106-bit significand has a zero appended at its low end. This zero makes
shifts by zero or one exact on the near subtraction path.

On the far path, write the smaller aligned magnitude as $q+t$, where $q$
is the retained integer and $0\le t<1$. A same-sign addition stores $A+q$.
An opposite-sign subtraction stores $A-q$ when $t=0$ and $A-q-1$ when
$t>0$. The latter decrement matters because the stored integer represents
the lower end of the unit interval containing the exact magnitude. The
sticky bit tells the rounder whether the exact value is strictly inside it.
For example, $8-3/4=7+1/4$ stores coefficient seven with sticky set.

The source uses an additional left shift on far subtraction to position
its rounding bits. Here the far packet uses the larger operand's original
grid. Its interval contract makes the rounding result independent of this
choice when the output grid has the required spacing.
-/

set_option autoImplicit false

namespace FormalArithmetic.Datapath.NearFar64

open FormalArithmetic.Float

/-- **Source:** §§17.1–17.2, construction of aligned-magnitude operands.
**Definition:** Unsigned 106-bit significands, their exponent distance, and the effective scale of the larger input.
**Rationale:** The exponent comparison and magnitude ordering happen before alignment.
**Formalization:** `subtract` is true for unlike signs. `negative` is the sign chosen for a nonzero result. -/
structure Inputs where
  large : BitVec 106
  small : BitVec 106
  distance : Nat
  exponent : Nat
  subtract : Bool
  negative : Bool

/-- **Source:** §§17.1–17.2, significand construction.
**Definition:** Append a zero bit to the 106-bit unsigned input.
**Rationale:** This makes the near path's possible one-bit shift exact.
**Formalization:** Widen to the 108-bit adder width before shifting. -/
def padded (a : BitVec 106) : BitVec 108 := a.zeroExtend 108 <<< 1

private theorem padded_value (a : BitVec 106) : (padded a).toNat = 2 * a.toNat := by
  have h : a.toNat < 2^106 := a.isLt
  rw [padded, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  simp only [Nat.reducePow]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem padded_fits (a : BitVec 106) : (padded a).toNat < 2^107 := by
  rw [padded_value]
  have := a.isLt
  omega

/-- **Source:** §17.2, `sigShft` and `shiftOut` in Lemmas 17.6–17.8.
**Definition:** Return the aligned low operand and a bit saying any discarded bit was set.
**Rationale:** Reversing the shift reconstructs the input exactly when the low tail was all zero.
**Formalization:** Both shifts stay at the 108-bit adder width. -/
def shiftTail (a : BitVec 108) (distance : Nat) : BitVec 108 × Bool :=
  let shifted := a >>> distance
  (shifted, decide (shifted <<< distance ≠ a))

/-- **Source:** §17.2, Lemma 17.6.
**Statement:** The alignment produces the floor of the scaled magnitude and the nonzero-tail bit.
**Proof:** The reverse shift multiplies the retained integer by the divisor, and this product fits the original word.
**Formalization:** The theorem covers distances equal to or greater than the adder width. -/
theorem shiftTail_correct (a : BitVec 108) (distance : Nat) :
    let d := 2^distance
    let out := shiftTail a distance
    out.1.toNat = a.toNat / d ∧ out.2 = decide (a.toNat % d ≠ 0) := by
  let d := 2^distance
  have divMod : d * (a.toNat / d) + a.toNat % d = a.toNat := Nat.div_add_mod ..
  have fit : (a.toNat / d) * d < 2^108 := by
    rw [Nat.mul_comm]
    have := a.isLt
    omega
  have undo : ((a >>> distance) <<< distance).toNat = (a.toNat / d) * d := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt fit
  refine ⟨by simp [shiftTail, Nat.shiftRight_eq_div_pow], ?_⟩
  change decide ((a >>> distance) <<< distance ≠ a) = decide (a.toNat % d ≠ 0)
  have he : ((a >>> distance) <<< distance) = a ↔ a.toNat % d = 0 := by
    rw [← BitVec.toNat_inj, undo, Nat.mul_comm]
    omega
  by_cases h : a.toNat % d = 0
  · rw [decide_eq_false (by simp [he.mpr h]), decide_eq_false (by simp [h])]
  · have hn : ((a >>> distance) <<< distance) ≠ a := fun eq => h (he.mp eq)
    simp [hn, h]

private theorem div_parts (a d : Nat) (positive : 0 < d) :
    (a : Rat) / (d : Rat) = ((a / d : Nat) : Rat) + (a % d : Nat) / (d : Rat) := by
  have hd : (d : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr positive)
  have h := congrArg (fun n : Nat => (n : Rat) / (d : Rat)) (Nat.div_add_mod a d)
  simp only [Rat.natCast_add, Rat.natCast_mul] at h
  simp only [Rat.div_def, Rat.add_mul] at h ⊢
  rw [Rat.mul_comm (d : Rat) ((a / d : Nat) : Rat), Rat.mul_assoc, Rat.mul_inv_cancel _ hd,
    Rat.mul_one] at h
  exact h.symm

private theorem cast_sub {a b : Nat} (h : b ≤ a) :
    ((a-b : Nat) : Rat) = (a : Rat)-b := by
  have eq := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel h)
  rw [Rat.natCast_add] at eq
  grind

private theorem tail_bounds (a d : Nat) (positive : 0 < d) :
    let tail := (a % d : Nat) / (d : Rat)
    0 ≤ tail ∧ tail < 1 ∧ (tail = 0 ↔ a % d = 0) := by
  have hd := Rat.natCast_pos.mpr positive
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hd))
  · rw [Rat.div_lt_iff hd, Rat.one_mul, Rat.natCast_lt_natCast]
    exact Nat.mod_lt _ positive
  · constructor
    · intro h
      have hm := congrArg (fun x : Rat => x * (d : Rat)) h
      rwa [Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.zero_mul, Rat.natCast_eq_zero_iff] at hm
    · intro h
      simp [h, Rat.div_def]

/-- **Source:** §17.2, exact magnitude on the grid of the operand with the higher exponent.
**Definition:** Compute the exact unscaled magnitude of the aligned sum or difference.
**Rationale:** The unshifted word has integer weight one on this grid.
**Formalization:** Rational arithmetic supplies a specification for the shorter stored packet. -/
def magnitude (p : Inputs) : Rat :=
  let large := ((padded p.large).toNat : Rat)
  let small := ((padded p.small).toNat : Rat) / ((2^p.distance : Nat) : Rat)
  if p.subtract then large - small else large + small

/-- **Source:** §§17.2–17.3, `sum` and `stk` in Lemma 17.9.
**Definition:** A bounded aligned coefficient and its sticky tail.
**Rationale:** The rounding stage needs the retained integer and whether the true magnitude is above it.
**Formalization:** Store the coefficient as a 108-bit unsigned word and keep a separate flag. -/
structure Aligned where
  coefficient : BitVec 108
  sticky : Bool

/-- **Source:** §§17.2–17.3, Lemma 17.9.
**Definition:** Add or subtract the aligned significands and carry forward the lost-bit flag.
**Rationale:** A discarded nonzero tail adds a borrow on subtraction.
**Formalization:** Encode that borrow as a one-word subtraction from the aligned difference. -/
def addAligned (p : Inputs) : Aligned :=
  let (lo, sticky) := shiftTail (padded p.small) p.distance
  let hi := padded p.large
  ⟨if p.subtract then hi - (lo + (BitVec.ofBool sticky).zeroExtend 108) else hi + lo, sticky⟩

private theorem addWord {a b : BitVec 108} (fit : a.toNat + b.toNat < 2^108) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt fit]

private theorem subWord {a b : BitVec 108} (order : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr order)

/-- **Source:** §17.3, Lemma 17.9, exact multiplier or binary addition case.
**Statement:** The packet is the floor of the exact magnitude; sticky distinguishes equality from a strict lower bound.
**Proof:** Decompose the shifted operand by Euclidean division, then apply the borrow rule.
**Formalization:** The magnitude ordering assumption guarantees that unsigned subtraction does not wrap. -/
theorem addAligned_correct (p : Inputs) (ordered : 0 ≤ magnitude p) :
    let out := addAligned p
    (out.coefficient.toNat : Rat) ≤ magnitude p ∧
      magnitude p < (out.coefficient.toNat : Rat) + 1 ∧
      (out.sticky = false ↔ magnitude p = (out.coefficient.toNat : Rat)) := by
  let a := padded p.large
  let b := padded p.small
  let q := (shiftTail b p.distance).1
  let lost := (shiftTail b p.distance).2
  let d : Nat := 2^p.distance
  let t : Rat := (b.toNat % d : Nat) / (d : Rat)
  obtain ⟨retained, discarded⟩ := shiftTail_correct b p.distance
  change q.toNat = b.toNat / d at retained
  change lost = decide (b.toNat % d ≠ 0) at discarded
  obtain ⟨tlo, thi, tz⟩ := tail_bounds b.toNat d (Nat.two_pow_pos _)
  change 0 ≤ t at tlo
  change t < 1 at thi
  change (t = 0 ↔ b.toNat % d = 0) at tz
  have decomp : (b.toNat : Rat) / (d : Rat) = (q.toNat : Rat) + t := by
    rw [retained]
    exact div_parts _ _ (Nat.two_pow_pos _)
  have qfit : q.toNat < 2^107 := by
    rw [retained]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (padded_fits p.small)
  have afit := padded_fits p.large
  change a.toNat < 2^107 at afit
  have lz : lost = false ↔ t = 0 := by
    simp [discarded, tz]
  have mag : magnitude p = if p.subtract then (a.toNat : Rat) - ((b.toNat : Rat) / (d : Rat))
    else (a.toNat : Rat) + ((b.toNat : Rat) / (d : Rat)) := rfl
  rw [decomp] at mag
  let extra : BitVec 108 := (BitVec.ofBool lost).zeroExtend 108
  have extraValue : extra.toNat = lost.toNat := by
    simp only [extra, BitVec.toNat_setWidth, BitVec.toNat_ofBool]
    have h : lost.toNat < 2^108 := by cases lost <;> decide
    rw [Nat.mod_eq_of_lt h]
  have sumFits : a.toNat + q.toNat < 2^108 := by omega
  have borrowFits : q.toNat + extra.toNat < 2^108 := by
    rw [extraValue]
    have : lost.toNat ≤ 1 := by cases lost <;> decide
    omega
  have borrowValue := (addWord borrowFits).trans (congrArg (q.toNat + ·) extraValue)
  change ((if p.subtract then a - (q + extra) else a + q).toNat : Rat) ≤ magnitude p ∧
    magnitude p < ((if p.subtract then a - (q + extra) else a + q).toNat : Rat) + 1 ∧
    (lost = false ↔ magnitude p = ((if p.subtract then a - (q + extra) else a + q).toNat : Rat))
  rw [mag] at ordered ⊢
  by_cases sub : p.subtract = true
  · simp only [sub, ite_true] at ordered ⊢
    cases hLost : lost
    · have hzero := lz.mp hLost
      have le : (q + extra).toNat ≤ a.toNat := by
        rw [borrowValue, hLost]
        change q.toNat + 0 ≤ a.toNat
        have hr : (q.toNat : Rat) ≤ a.toNat := by grind
        exact Nat.add_zero q.toNat ▸ Rat.natCast_le_natCast.mp hr
      rw [subWord le, borrowValue, hLost, Bool.toNat_false]
      have hq : q.toNat ≤ a.toNat := by rw [borrowValue, hLost] at le; exact le
      rw [Nat.add_zero, cast_sub hq]
      rw [hzero]
      grind
    · have ht : t ≠ 0 := fun hz => by have ht := lz.mpr hz; simp [hLost] at ht
      have qlt : q.toNat < a.toNat := Rat.natCast_lt_natCast.mp (by grind)
      have le : (q + extra).toNat ≤ a.toNat := by
        rw [borrowValue, hLost]
        change q.toNat + 1 ≤ a.toNat
        omega
      rw [subWord le, borrowValue, hLost, Bool.toNat_true]
      rw [cast_sub (by omega : q.toNat + 1 ≤ a.toNat), Rat.natCast_add]
      grind
  · simp only [ite_eq_right sub, addWord sumFits, Rat.natCast_add]
    rw [lz]
    grind

private theorem nearTail (p : Inputs) (near : p.distance ≤ 1) :
    (shiftTail (padded p.small) p.distance).2 = false := by
  have h := (shiftTail_correct (padded p.small) p.distance).2
  change (shiftTail (padded p.small) p.distance).2 = decide ((padded p.small).toNat % 2^p.distance ≠ 0) at h
  rw [h, padded_value]
  have small : p.distance = 0 ∨ p.distance = 1 := by omega
  rcases small with ds | ds <;> rw [ds] <;> simp [Nat.mod_one]

/-- **Source:** §17.2, Lemma 17.7, and §17.5, Lemma 17.13.
**Statement:** Near subtraction discards no nonzero tail and its stored coefficient is exact.
**Proof:** An even significand has zero remainder when divided by one or two.
**Formalization:** The appended bit and the exponent distance suffice for exactness. -/
theorem near_exact (p : Inputs) (near : p.distance ≤ 1) (ordered : 0 ≤ magnitude p) :
    (addAligned p).sticky = false ∧ (addAligned p).coefficient.toNat = magnitude p := by
  have h := nearTail p near
  change (addAligned p).sticky = false at h
  exact ⟨h, ((addAligned_correct p ordered).2.2.mp h).symm⟩

/-- **Source:** §§17.1 and 17.5, scaling function `δ`.
**Definition:** The exponent of the low significand bit for a biased exponent field.
**Rationale:** Biased exponents zero and one share an effective exponent.
**Formalization:** Subtract binary64's bias of 1023 and the 106 low significand positions. -/
def unitExponent (field : Nat) : Int := (max 1 field : Int) - 1129

private theorem scaleNat (n : Nat) : binaryScale (n : Int) = ((2^n : Nat) : Rat) := by
  simp [binaryScale, Rat.zpow_natCast]

/-- **Source:** §17.5, Lemmas 17.12–17.13.
**Statement:** The near-path LZA and normalizing shift preserve the exact aligned magnitude.
**Proof:** Apply the bounded normalizer to the exact near difference and transfer its left shift into the scaling exponent.
**Formalization:** The positive-magnitude hypothesis is the near datapath's nonzero case. -/
theorem near_normalized (p : Inputs) (near : p.distance ≤ 1) (sub : p.subtract = true)
    (positive : 0 < magnitude p) :
    let shifted := (shiftTail (padded p.small) p.distance).1
    let result := normalizeNear64 (padded p.large) shifted p.exponent
    (result.significand.toNat : Rat) * binaryScale (unitExponent result.exponent) =
      magnitude p * binaryScale (unitExponent p.exponent) := by
  let a := padded p.large
  let b := padded p.small
  let q := (shiftTail b p.distance).1
  let result := normalizeNear64 a q p.exponent
  have h := nearTail p near
  change (shiftTail b p.distance).2 = false at h
  have qt := (shiftTail_correct b p.distance).1
  change q.toNat = b.toNat / 2^p.distance at qt
  have whole : (b.toNat : Rat) / ((2^p.distance : Nat) : Rat) = (q.toNat : Rat) := by
    have rem := (shiftTail_correct b p.distance).2
    rw [h, eq_comm, decide_eq_false_iff_not] at rem
    have zero : b.toNat % 2^p.distance = 0 := Decidable.byContradiction rem
    rw [div_parts _ _ (Nat.two_pow_pos _), zero, qt]
    simp [Rat.div_def, Rat.add_zero]
  have mag : magnitude p = (a.toNat : Rat) - (q.toNat : Rat) := by
    unfold magnitude
    rw [ite_eq_left sub, whole]
  have order : q.toNat < a.toNat := Rat.natCast_lt_natCast.mp (by rw [mag] at positive; grind)
  obtain ⟨coef, _, _, scale⟩ := normalizeNear64_correct a q p.exponent (padded_fits p.large) order
  change result.significand.toNat = (a.toNat - q.toNat) * 2^result.shift at coef
  change result.shift + max 1 result.exponent = max 1 p.exponent at scale
  have align : (result.shift : Int) + unitExponent result.exponent = unitExponent p.exponent := by
    unfold unitExponent
    omega
  change (result.significand.toNat : Rat) * binaryScale (unitExponent result.exponent) = _
  rw [coef, Rat.natCast_mul, ← scaleNat, Rat.mul_assoc, ← binaryScale_add, align, cast_sub (by omega)]
  rw [mag]

private theorem integerCut {x : Rat} {m n : Nat} (lo : (m : Rat) < x) (hi : x < (m : Rat) + 1) :
    ((n : Rat) ≤ x ↔ n ≤ m) ∧ x ≠ (n : Rat) := by
  by_cases order : n ≤ m
  · have le := Rat.natCast_le_natCast.mpr order
    exact ⟨by grind, by grind⟩
  · have le := Rat.natCast_le_natCast.mpr (show m + 1 ≤ n by omega)
    rw [Rat.natCast_add] at le
    exact ⟨by grind, by grind⟩

private theorem half_mul_span (half : Nat) :
    (1 / 2 : Rat) * ((half * 2 : Nat) : Rat) = (half : Rat) := by
  rw [Rat.natCast_mul, Rat.mul_comm (half : Rat), ← Rat.mul_assoc]
  change (1 / 2 : Rat) * 2 * (half : Rat) = (half : Rat)
  rw [Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0), Rat.one_mul]

private theorem unitParts (m k : Nat) (x : Rat) (lo : (m : Rat) < x) (hi : x < (m : Rat) + 1) :
    let span := 2^k * 2
    let q := m/span
    let scaled := x/(span : Rat)
    scaled.floor = (q : Int) ∧
      guardSticky (scaled - (q : Rat)) = (decide (q*span + 2^k ≤ m), true) := by
  let span : Nat := 2^k * 2
  let q := m/span
  let d : Rat := (span : Rat)
  let scaled := x/d
  let tail := scaled - (q : Rat)
  have hpN : 0 < span := Nat.mul_pos (Nat.two_pow_pos _) (by decide)
  have hp : 0 < d := Rat.natCast_pos.mpr hpN
  have qlo : q*span ≤ m := Nat.div_mul_le_self ..
  have qhi : m+1 ≤ (q+1)*span := by
    have := (Nat.div_lt_iff_lt_mul hpN).mp (show m/span < q+1 by omega)
    omega
  have loR := Rat.natCast_le_natCast.mpr qlo
  have hiR := Rat.natCast_le_natCast.mpr qhi
  simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] at loR hiR
  have lower : (q : Rat) < scaled := (Rat.lt_div_iff hp).mpr (by grind)
  have upper : scaled < (q : Rat) + 1 := (Rat.div_lt_iff hp).mpr (by grind)
  have floor : scaled.floor = (q : Int) := by
    have loF := Rat.le_floor_iff.mpr (show ((q : Int) : Rat) ≤ scaled from Rat.le_of_lt lower)
    have hiF := Rat.floor_lt_iff.mpr (show scaled < ((q+1 : Nat) : Rat) by simpa using upper)
    omega
  have half : (1/2 : Rat) * d = ((2^k : Nat) : Rat) := half_mul_span _
  have threshold : ((q : Rat) + 1/2) * d = ((q*span + 2^k : Nat) : Rat) := by
    rw [Rat.add_mul, half, Rat.natCast_add, Rat.natCast_mul]
  have hcomp : ((1/2 : Rat) ≤ tail) ↔ q*span + 2^k ≤ m := by
    have hshift : tail < (1/2 : Rat) ↔ scaled < (q : Rat) + 1/2 := by
      dsimp only [tail]
      grind
    have hrel : ((1/2 : Rat) ≤ tail) ↔ ((q*span + 2^k : Nat) : Rat) ≤ x := by
      rw [← Rat.not_lt, ← Rat.not_lt, hshift, Rat.div_lt_iff hp, threshold]
    exact hrel.trans (integerCut lo hi).1
  have restored : tail*d + (q : Rat)*d = x := by
    simp only [tail, scaled, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul,
      Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    grind
  have nz : tail ≠ 0 := by
    intro eq
    rw [eq, Rat.zero_mul, Rat.zero_add, ← Rat.natCast_mul] at restored
    exact (integerCut (n := q*span) lo hi).2 restored.symm
  have nh : tail ≠ 1/2 := by
    intro eq
    rw [eq, Rat.add_comm, ← Rat.add_mul, threshold] at restored
    exact (integerCut (n := q*span+2^k) lo hi).2 restored.symm
  refine ⟨floor, ?_⟩
  change guardSticky tail = (decide (q*span+2^k ≤ m), true)
  by_cases hit : q*span+2^k ≤ m
  · simp [guardSticky, hit, hcomp.mpr hit, nh]
  · have miss : ¬ (1/2 : Rat) ≤ tail := fun h => hit (hcomp.mp h)
    simp [guardSticky, hit, miss, nz]

/-- **Source:** §§17.3 and 17.6, Lemmas 17.9 and 17.15.
**Statement:** All values strictly inside the same unit interval round identically on a binary grid at least twice as coarse.
**Proof:** Both values lie on the same side of every integer cut, including the retained-index and midpoint cuts.
**Formalization:** Their guard and retained index agree, and both have a nonzero sticky remainder. -/
theorem roundGrid_openUnit (mode : RoundingMode) (negative : Bool) (unit x y : Rat)
    (m k : Nat) (positive : 0 < unit)
    (lx : (m : Rat) < x) (hx : x < (m : Rat) + 1)
    (ly : (m : Rat) < y) (hy : y < (m : Rat) + 1) :
    let step := unit * (((2^k * 2 : Nat)) : Rat)
    let input (z : Rat) := if negative then -(z*unit) else z*unit
    roundGrid mode step (input x) = roundGrid mode step (input y) := by
  let n : Nat := 2^k * 2
  let d : Rat := (n : Rat)
  let step := unit*d
  let input (z : Rat) := if negative then -(z*unit) else z*unit
  have prep (z : Rat) (lz : (m : Rat) < z) (hz : z < (m : Rat) + 1) :
      let scaled := z/d
      roundGrid mode step (input z) =
        let q := m/n
        let guard := decide (q*n + 2^k ≤ m)
        let i := roundIncrement mode negative (decide ((q : Int) % 2 = 1)) guard true
        let mag := (((q : Int) + (i.toNat : Int)) : Rat)*step
        ⟨if negative then -mag else mag, true⟩ := by
    have zpos : 0 < z := Std.lt_of_le_of_lt Rat.natCast_nonneg lz
    have zp : 0 < z*unit := Rat.mul_pos zpos positive
    have neg : decide (input z < 0) = negative := by
      cases negative
      · exact decide_eq_false (Rat.not_lt.mpr (Rat.le_of_lt zp))
      · exact decide_eq_true (by change -(z*unit) < 0; grind)
    have scale : (if negative then -input z else input z)/step = z/d := by
      have cancel : (z*unit)/step = z/d := by
        unfold step
        simp only [Rat.div_def, Rat.inv_mul_rev]
        grind [Rat.mul_inv_cancel unit (Rat.ne_of_gt positive)]
      cases negative
      · exact cancel
      · simpa [input, Rat.neg_neg] using cancel
    obtain ⟨iq, bits⟩ := unitParts m k z lz hz
    change (z/d).floor = (m/n : Nat) at iq
    change guardSticky (z/d - ((m/n : Nat) : Rat)) = (decide ((m/n)*n + 2^k ≤ m), true) at bits
    simp only [roundGrid, neg, scale, iq, Rat.intCast_natCast, bits, Bool.or_true, Rat.intCast_add]
  exact (prep x lx hx).trans (prep y ly hy).symm

/-!
## Two cycle observations

The first cycle aligns the significands and adds or subtracts them. A nonzero
near subtraction also uses the leading-zero anticipator and the capped
normalizing shift. Only the coefficient, low-bit weight, and sticky flag
are needed to carry its magnitude across the cycle boundary. The second
cycle rounds on a supplied binary grid and reports whether the result was
inexact. This interface makes the arithmetic proof usable with either a
precision-selected grid or the fixed subnormal grid.
-/

/-- **Source:** Chapter 17, discussion of the two cycles, and §17.5.
**Definition:** Coefficient, low-bit exponent, and sticky flag produced by the first cycle.
**Rationale:** The rounding stage consumes the normalized significand and its scale.
**Formalization:** `negative` holds the prepared sign independently of the magnitude. -/
structure StageOne where
  coefficient : BitVec 108
  exponent : Int
  sticky : Bool
  negative : Bool
  deriving DecidableEq

/-- **Source:** §§17.2–17.5, first-cycle alignment, addition and normalization.
**Definition:** Align and add the operands, then normalize a nonzero near subtraction.
**Rationale:** Leading-zero anticipation handles cancellation on the exact near path.
**Formalization:** Far operations preserve an interval and its sticky bit on the alignment grid. -/
def firstCycle (p : Inputs) : StageOne :=
  let aligned := addAligned p
  if p.subtract && decide (p.distance ≤ 1) && decide (aligned.coefficient ≠ 0) then
    let shifted := (shiftTail (padded p.small) p.distance).1
    let normalized := normalizeNear64 (padded p.large) shifted p.exponent
    ⟨normalized.significand, unitExponent normalized.exponent, false, p.negative⟩
  else
    ⟨aligned.coefficient, unitExponent p.exponent, aligned.sticky, p.negative⟩

/-- **Source:** §§17.5–17.6, exact scaled magnitude at the boundary between the two cycles.
**Definition:** The unsigned mathematical value presented to the bounded addition datapath.
**Rationale:** The common alignment scale converts the unscaled exact magnitude to the binary64 value.
**Formalization:** The value is rational only in the specification. -/
def exactMagnitude (p : Inputs) : Rat := magnitude p * binaryScale (unitExponent p.exponent)

/-- **Source:** §§17.3 and 17.5, Lemmas 17.9 and 17.13.
**Definition:** The packet's coefficient is the lower endpoint in units of its stored scale.
**Rationale:** The first cycle needs to distinguish an exact value from a lost nonzero tail.
**Formalization:** The predicate is independent of the output grid chosen for rounding. -/
def StageOne.Represents (packet : StageOne) (exact : Rat) : Prop :=
  let units := exact / binaryScale packet.exponent
  (packet.coefficient.toNat : Rat) ≤ units ∧
    units < (packet.coefficient.toNat : Rat) + 1 ∧
    (packet.sticky = false ↔ units = (packet.coefficient.toNat : Rat))

/-- **Source:** §§17.2–17.5, first-cycle arithmetic invariant.
**Statement:** The registered word packet represents the exact sum magnitude, with exactness tracked by sticky.
**Proof:** Apply the word alignment contract or the near normalizer's scale identity according to the path selection.
**Formalization:** The scale may change on the near path. The sign is forwarded separately. -/
theorem firstCycle_correct (p : Inputs) (ordered : 0 ≤ magnitude p) :
    (firstCycle p).Represents (exactMagnitude p) ∧ (firstCycle p).negative = p.negative := by
  dsimp only [firstCycle]
  split
  · next h =>
      have sub : p.subtract = true := by simp at h; exact h.1.1
      have near : p.distance ≤ 1 := by simp at h; exact h.1.2
      have nonzero : (addAligned p).coefficient ≠ 0 := by simp at h; exact h.2
      have pos : 0 < magnitude p := by
        have eq := (near_exact p near ordered).2
        have nz : (addAligned p).coefficient.toNat ≠ 0 := by
          intro e
          apply nonzero
          apply BitVec.eq_of_toNat_eq
          exact e
        have := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero nz)
        rwa [eq] at this
      have norm := near_normalized p near sub pos
      let result := normalizeNear64 (padded p.large) (shiftTail (padded p.small) p.distance).1 p.exponent
      change (result.significand.toNat : Rat) * binaryScale (unitExponent result.exponent) = _ at norm
      have exactUnits : exactMagnitude p / binaryScale (unitExponent result.exponent) =
          (result.significand.toNat : Rat) := by
        rw [exactMagnitude, ← norm, Rat.mul_div_cancel (Rat.ne_of_gt (binaryScale_pos _))]
      refine ⟨?_, rfl⟩
      change (result.significand.toNat : Rat) ≤ exactMagnitude p / binaryScale (unitExponent result.exponent) ∧
        exactMagnitude p / binaryScale (unitExponent result.exponent) < (result.significand.toNat : Rat) + 1 ∧
        (false = false ↔ exactMagnitude p / binaryScale (unitExponent result.exponent) =
          (result.significand.toNat : Rat))
      rw [exactUnits]
      grind
  · refine ⟨?_, rfl⟩
    have exactUnits : exactMagnitude p / binaryScale (unitExponent p.exponent) = magnitude p := by
      rw [exactMagnitude, Rat.mul_div_cancel (Rat.ne_of_gt (binaryScale_pos _))]
    unfold StageOne.Represents
    simp only [exactUnits]
    exact addAligned_correct p ordered

/-- **Source:** §§17.2–17.3, far alignment of normalized magnitudes.
**Statement:** When the higher operand is normal, an inexact alignment leaves its leading one at bit 105 or higher.
**Proof:** Inexactness requires an exponent distance of at least two, so the smaller magnitude is less than half the minimum larger magnitude.
**Formalization:** An exponent distance reflects two nonnegative effective exponent fields, each at least one. -/
theorem far_packet_bound (p : Inputs) (ordered : 0 ≤ magnitude p)
    (distance : p.distance < max 1 p.exponent)
    (normal : 1 < p.exponent → 2^105 ≤ p.large.toNat)
    (sticky : (firstCycle p).sticky = true) :
    2^105 ≤ (firstCycle p).coefficient.toNat ∧ (firstCycle p).exponent = unitExponent p.exponent := by
  have far : 1 < p.distance := by
    apply Decidable.byContradiction
    intro h
    have near : p.distance ≤ 1 := by omega
    have exact := (near_exact p near ordered).1
    dsimp only [firstCycle] at sticky
    split at sticky <;> simp_all
  have inputBig : 2^106 ≤ (padded p.large).toNat := by
    rw [padded_value]
    have h := normal (by omega)
    omega
  let divisor := 2^p.distance
  have hd : 4 ≤ divisor := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 2 ≤ p.distance)
  have dp : 0 < (divisor : Rat) := Rat.natCast_pos.mpr (by omega)
  have ratio : ((padded p.small).toNat : Rat) / (divisor : Rat) < ((2^105 : Nat) : Rat) := by
    have hs := Rat.natCast_lt_natCast.mpr (padded_fits p.small)
    have hr := Rat.natCast_le_natCast.mpr hd
    have positive : 0 ≤ ((2^105 : Nat) : Rat) := Rat.natCast_nonneg
    have prod := Rat.mul_le_mul_of_nonneg_left hr positive
    apply (Rat.div_lt_iff dp).mpr
    have splitPow : ((2^107 : Nat) : Rat) = ((2^105 : Nat) : Rat) * ↑(4 : Nat) := by
      rw [← Rat.natCast_mul]
    rw [splitPow] at hs
    exact Std.lt_of_lt_of_le hs prod
  have low : ((2^105 : Nat) : Rat) ≤ magnitude p := by
    have lb := Rat.natCast_le_natCast.mpr inputBig
    have nn : 0 ≤ ((padded p.small).toNat : Rat) / (divisor : Rat) := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr dp))
    have dbl : ((2^106 : Nat) : Rat) = ((2^105 : Nat) : Rat) + ((2^105 : Nat) : Rat) := by
      rw [← Rat.natCast_add]
    rw [dbl] at lb
    change ((2^105 : Nat) : Rat) ≤
      if p.subtract then ((padded p.large).toNat : Rat) - ((padded p.small).toNat : Rat) / (divisor : Rat)
      else ((padded p.large).toNat : Rat) + ((padded p.small).toNat : Rat) / (divisor : Rat)
    split <;> grind
  have farPath : firstCycle p = ⟨(addAligned p).coefficient, unitExponent p.exponent,
      (addAligned p).sticky, p.negative⟩ := by
    have notNear : ¬p.distance ≤ 1 := by omega
    simp [firstCycle, notNear]
  rw [farPath]
  refine ⟨?_, rfl⟩
  change 2^105 ≤ (addAligned p).coefficient.toNat
  apply Decidable.byContradiction
  intro lt
  have hle : (addAligned p).coefficient.toNat + 1 ≤ 2^105 := by omega
  have hleR := Rat.natCast_le_natCast.mpr hle
  rw [Rat.natCast_add] at hleR
  have hi := (addAligned_correct p ordered).2.1
  grind

/-- **Source:** §§17.2 and 17.6, the sign of the unrounded sum.
**Definition:** Apply the prepared sign to a magnitude.
**Rationale:** Alignment and normalization work on unsigned significands.
**Formalization:** The architectural zero sign is specified separately. -/
def signed (negative : Bool) (magnitude : Rat) : Rat :=
  if negative then -magnitude else magnitude

/-- **Source:** §§17.3 and 17.6, the retained coefficient and sticky tail.
**Definition:** An exact packet denotes its coefficient; a sticky packet selects the midpoint of its unit interval.
**Rationale:** The far path retains only enough discarded information to round on a coarser binary grid.
**Formalization:** Use this rational representative for specifications of the late rounding and flag stage. -/
def representative (packet : StageOne) : Rat :=
  (packet.coefficient.toNat : Rat) + if packet.sticky then 1/2 else 0

/-- **Source:** §17.6, rounding uses a retained coefficient and sticky.
**Definition:** Round the first-cycle packet on a binary grid at least twice as coarse as the stored word.
**Rationale:** A set sticky bit selects any interior point of the final discarded unit interval.
**Formalization:** Choose the midpoint of that unit. The grid span is `2^k * 2` packet units. -/
def secondCycle (mode : RoundingMode) (packet : StageOne) (k : Nat) : Rounded :=
  let unit := binaryScale packet.exponent
  roundGrid mode (unit * ((2^k * 2 : Nat) : Rat))
    (signed packet.negative (representative packet * unit))

/-- **Source:** §§17.3 and 17.6, Lemmas 17.9 and 17.15.
**Statement:** The second cycle rounds the exact operation value on the selected grid, including the inexact flag.
**Proof:** An exact packet evaluates at its coefficient; a sticky packet and its representative lie in the same open unit interval.
**Formalization:** Round either signed magnitude with the same binary spacing and rounding mode. -/
theorem secondCycle_correct (mode : RoundingMode) (packet : StageOne) (exact : Rat) (k : Nat)
    (rep : packet.Represents exact) :
    secondCycle mode packet k =
      roundGrid mode (binaryScale packet.exponent * ((2^k * 2 : Nat) : Rat))
        (signed packet.negative exact) := by
  let unit := binaryScale packet.exponent
  let units := exact / unit
  let m := packet.coefficient.toNat
  have positive := binaryScale_pos packet.exponent
  have exactForm : units * unit = exact := Rat.div_mul_cancel (Rat.ne_of_gt positive)
  obtain ⟨lo, hi, eq⟩ := rep
  change (m : Rat) ≤ units at lo
  change units < (m : Rat)+1 at hi
  change packet.sticky = false ↔ units = (m : Rat) at eq
  cases sticky : packet.sticky
  · have same := eq.mp sticky
    have representative_eq : representative packet = units := by
      simp [representative, sticky, same, m, Rat.add_zero]
    rw [secondCycle, representative_eq, exactForm]
  · have notEq : units ≠ (m : Rat) := by
      intro h; have := eq.mpr h; rw [sticky] at this; contradiction
    have strict : (m : Rat) < units := by grind
    have repLo : (m : Rat) < representative packet := by simp [representative, sticky, m]; grind
    have repHi : representative packet < (m : Rat)+1 := by simp [representative, sticky, m]; grind
    have h := roundGrid_openUnit mode packet.negative unit _ units m k positive repLo repHi strict hi
    refine (show secondCycle mode packet k = _ from h).trans ?_
    change roundGrid mode (unit * ((2^k * 2 : Nat) : Rat)) (signed packet.negative (units*unit)) = _
    rw [exactForm]

/-- **Source:** Chapter 17 introduction, the order of the two arithmetic cycles.
**Definition:** Sample a prepared transaction, produce its word packet at clock one, and round at clock two.
**Rationale:** The schedule exposes both the alignment/normalization boundary and the final arithmetic result.
**Formalization:** The sum type records which observation is available and the final output holds thereafter. -/
def observation (mode : RoundingMode) (p : Inputs) (k : Nat) : Nat → Option (StageOne ⊕ Rounded)
  | 0 => none
  | 1 => some (.inl (firstCycle p))
  | _+2 => some (.inr (secondCycle mode (firstCycle p) k))

/-- **Source:** Chapter 17 introduction and §§17.2–17.6.
**Statement:** Observing the second cycle gives the reference rounding of the exact aligned input.
**Proof:** Compose the proved first-cycle invariant with the second-cycle rounding theorem.
**Formalization:** The equation includes status through `Rounded.inexact` and is valid after any extra held cycles. -/
theorem observation_correct (mode : RoundingMode) (p : Inputs) (k extra : Nat)
    (ordered : 0 ≤ magnitude p) :
    observation mode p k (extra+2) = some (.inr
      (roundGrid mode (binaryScale (firstCycle p).exponent * ((2^k * 2 : Nat) : Rat))
        (signed p.negative (exactMagnitude p)))) := by
  obtain ⟨h, sign⟩ := firstCycle_correct p ordered
  change some (Sum.inr (α := StageOne) (secondCycle mode (firstCycle p) k)) = _
  rw [secondCycle_correct mode _ _ k h, sign]

end FormalArithmetic.Datapath.NearFar64
