import FormalArithmetic.Datapath.GraphicsAlignment
import FormalArithmetic.Datapath.Radix8

/-!
# Graphics FMA guard and sticky slices

At the last rounding step, a tail of exactly half a unit and a tail
barely larger than half a unit can demand different output words. The
guard bit gives the first discarded bit. Sticky records whether any
lower bit was set, including ones lost during alignment. To locate the
guard, the predictor shifts the leading one toward bit 76. If it lands
at bit 77, the circuit selects its 25-bit slice one position higher
and reduces the reported shift by one. Either slice supplies the same
kind of packet with 24 retained bits, a guard bit, and sticky.
-/

set_option autoImplicit false

namespace FormalArithmetic.Datapath

open FormalArithmetic.Float

/-- **Source:** Russinoff, §22.4, Lemma 22.23 and the companion `fadd32`.
**Definition:** Select the retained significand and guard, with the sticky flag.
**Rationale:** The top-bit correction moves both slice boundaries one place.
**Formalization:** The low bit of the returned 25-bit word is guard. Its upper
24 bits include the leading bit when the result is normal. -/
def graphicsRoundSlice (shifted : BitVec 78) (over alignmentSticky : Bool) : BitVec 25 × Bool :=
  let cut := 52 + over.toNat
  (shifted.extractLsb' cut 25,
    alignmentSticky || decide (shifted.toNat % 2^cut ≠ 0))

private theorem graphicsRoundSlice_fit (shifted : BitVec 78) (over : Bool) (ht : shifted.msb = over) :
    shifted.toNat / 2^(52 + over.toNat) < 2^25 := by
  have fit := shifted.isLt
  cases over
  · have small := BitVec.msb_eq_false_iff_two_mul_lt.mp ht
    simp only [Bool.toNat_false, Nat.add_zero]
    omega
  · simp only [Bool.toNat_true]
    omega

/-- **Source:** Russinoff, §22.4, Lemma 22.23.
**Statement:** The selected half-unit word and sticky flag are the quotient and
inexactness of the corrected shifted magnitude at the guard position.
**Proof:** Divide out the extra factor of two on the over-shift branch.
The same cancellation applies to the discarded remainder's nonzero test.
**Formalization:** Work with the actual 78-bit word and a certificate that no
high bits were lost during the left shift. -/
theorem graphicsRoundSlice_correct (shifted : BitVec 78) (over alignmentSticky : Bool)
    (ht : shifted.msb = over) (m q : Nat) (value : shifted.toNat = m * 2^(q + over.toNat)) :
    let result := graphicsRoundSlice shifted over alignmentSticky
    let corrected := m * 2^q
    result.1.toNat = corrected / 2^52 ∧
      result.2 = (alignmentSticky || decide (corrected % 2^52 ≠ 0)) := by
  have fit := graphicsRoundSlice_fit shifted over ht
  simp only [graphicsRoundSlice, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt fit]
  rw [value, Nat.pow_add 2 q]
  have pw : 2^(52 + over.toNat) = 2^52 * 2^over.toNat := Nat.pow_add 2 _ _
  rw [pw, ← Nat.mul_assoc,
    Nat.mul_div_mul_right _ _ (Nat.two_pow_pos over.toNat), Nat.mul_mod_mul_right]
  refine ⟨rfl, ?_⟩
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, ne_eq, Nat.mul_eq_zero,
    Nat.ne_of_gt (Nat.two_pow_pos over.toNat), or_false]

private theorem graphicsHalfGrid_floor (m q : Nat) (value : Rat) (sticky : Bool)
    (lo : (m : Rat) ≤ value) (hi : value < (m : Rat) + 1)
    (exact : (m : Rat) = value ↔ sticky = false) (keep : sticky = true → q ≤ 52) :
    let halfUnits := value * ((2^q : Nat) : Rat) / ((2^52 : Nat) : Rat)
    let n := m * 2^q
    halfUnits.floor = (n / 2^52 : Nat) ∧
      decide (halfUnits = (halfUnits.floor : Rat)) =
        !(sticky || decide (n % 2^52 ≠ 0)) := by
  let d := 2^52
  let p := 2^q
  let n := m * p
  let k := n / d
  let halfUnits := value * (p : Rat) / (d : Rat)
  have dpos : 0 < d := Nat.two_pow_pos 52
  have ppos : 0 < p := Nat.two_pow_pos q
  have dl : (0 : Rat) < d := Rat.natCast_pos.mpr dpos
  have pl : (0 : Rat) < p := Rat.natCast_pos.mpr ppos
  have kl : k * d ≤ n := Nat.div_mul_le_self ..
  have kh : n < (k + 1) * d := (Nat.div_lt_iff_lt_mul dpos).mp (by omega : n / d < k + 1)
  have nlo : ((k * d : Nat) : Rat) ≤ (m : Rat) * (p : Rat) := by
    rw [← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr kl
  have floorLo : (k : Rat) ≤ halfUnits := by
    apply Rat.not_lt.mp
    intro fail
    have v := (Rat.div_lt_iff dl).mp fail
    have low := Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt pl)
    rw [Rat.natCast_mul] at nlo
    exact Rat.not_lt.mpr (Rat.le_trans nlo low) v
  have floorHi : halfUnits < (k : Rat) + 1 := by
    apply (Rat.div_lt_iff dl).mpr
    cases hs : sticky
    · rw [← exact.mpr hs]
      change m * p < (k + 1) * d at kh
      simpa only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] using
        Rat.natCast_lt_natCast.mpr kh
    · have divide : p ∣ d := Nat.pow_dvd_pow 2 (keep hs)
      obtain ⟨v, hv⟩ := divide
      have bigger : (m+1)*p ≤ (k+1)*d := by
        have within : m < (k+1)*v := by
          rw [hv, Nat.mul_left_comm] at kh
          change m * p < _ at kh
          rw [Nat.mul_comm m p] at kh
          exact (Nat.mul_lt_mul_left ppos).mp kh
        rw [hv, Nat.mul_left_comm, Nat.mul_comm (m+1)]
        exact Nat.mul_le_mul_left p (by omega)
      have up := Rat.mul_lt_mul_of_pos_right hi pl
      exact Std.lt_of_lt_of_le up (by
        simpa only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] using
          Rat.natCast_le_natCast.mpr bigger)
  have floorEq : halfUnits.floor = (k : Int) := by
    have l := Rat.le_floor_iff.mpr (show ((k : Int) : Rat) ≤ halfUnits from by simpa only [Rat.intCast_natCast] using floorLo)
    have h := Rat.floor_lt_iff.mpr (show halfUnits < ((↑k + 1 : Int) : Rat) from by simpa only [Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one] using floorHi)
    omega
  have eqv : halfUnits = (k : Rat) ↔ sticky = false ∧ n % d = 0 := by
    have restored : halfUnits * (d : Rat) = value * (p : Rat) :=
      Rat.div_mul_cancel (Rat.ne_of_gt dl)
    constructor
    · intro hv
      rw [hv, ← Rat.natCast_mul] at restored
      have low := Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt pl)
      have equality : ((k*d : Nat) : Rat) = (m : Rat) * (p : Rat) :=
        Rat.le_antisymm nlo (restored.symm ▸ low)
      have mid : value * (p : Rat) = (m : Rat) * (p : Rat) := restored.symm.trans equality
      have point : (m : Rat) = value :=
        Rat.le_antisymm lo (Rat.le_of_mul_le_mul_right (mid ▸ Rat.le_refl) pl)
      have whole := Nat.mod_add_div n d
      rw [← Rat.natCast_mul] at equality
      have eqN := Rat.natCast_inj.mp equality
      rw [Nat.mul_comm d] at whole
      exact ⟨exact.mp point, by omega⟩
    · rintro ⟨inex, rem⟩
      have whole := Nat.mod_add_div n d
      have eqN : k * d = n := by rw [rem, Nat.zero_add, Nat.mul_comm d] at whole; exact whole
      change value * (p : Rat) / (d : Rat) = _
      rw [← exact.mpr inex, ← Rat.natCast_mul]
      change (n : Rat) / (d : Rat) = _
      rw [← eqN, Rat.natCast_mul]
      exact Rat.mul_div_cancel (Rat.ne_of_gt dl)
  change halfUnits.floor = (k : Int) ∧
    decide (halfUnits = (halfUnits.floor : Rat)) = !(sticky || decide (n % d ≠ 0))
  rw [floorEq]
  refine ⟨rfl, Bool.eq_iff_iff.mpr ?_⟩
  rw [decide_eq_true_eq, Rat.intCast_natCast, eqv]
  cases sticky <;> by_cases hr : n % d = 0 <;> simp [hr]

/-- **Source:** Russinoff, §22.4, Lemmas 22.19 and 22.23–22.26.
**Definition:** The data the graphics adder gives to the final rounding increment.
**Rationale:** The half-unit word contains the retained coefficient and guard,
and sticky describes all lower bits.
**Formalization:** The corrected count determines the spacing shared by the two
slice paths. -/
structure GraphicsRoundPacket where
  /-- The retained coefficient and guard, measured in half units. -/
  halfUnits : BitVec 25
  /-- True if any bits below guard were discarded. -/
  sticky : Bool
  /-- The sign selected by the aligned addition. -/
  negative : Bool
  /-- The corrected shift sent to the output exponent logic. -/
  shift : Nat
  deriving Repr

/-- **Source:** Russinoff, §22.4, finite nonsevere `fadd32` addition path.
**Definition:** Execute alignment, Han–Carlson addition, prediction and output slicing.
**Rationale:** Pass the actual shifted magnitude and its correction bit to the guard and sticky logic.
**Formalization:** The caller selects the source exponent order and supplies the
rebased exponent `sumExp`. The packet describes the post-normalization path. -/
def graphicsRoundPacket (large small : BitVec 48) (distance sumExp : Nat)
    (sub largeNegative : Bool) : GraphicsRoundPacket :=
  let inputs := graphicsAlignedAddends large small distance sub
  let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 sub largeNegative inputs.2.2
  let mask := graphicsLZAMask inputs.1 inputs.2.1
  let norm := graphicsNormalize result.1 mask sumExp
  let bits := graphicsRoundSlice norm.1 norm.2.1 inputs.2.2
  ⟨bits.1, bits.2, result.2.1, norm.2.2⟩

private theorem graphicsRoundPacket_alignment (large small : BitVec 48) (distance sumExp : Nat)
    (sub largeNegative : Bool) (inRange : 896 ≤ sumExp) :
    let inputs := graphicsAlignedAddends large small distance sub
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 sub largeNegative inputs.2.2
    let packet := graphicsRoundPacket large small distance sumExp sub largeNegative
    result.2.2 = false → result.1.toNat ≠ 0 →
      (sub = true → result.1.toNat = 1 → sumExp ≤ 971) →
    packet.shift = min (sumExp - 896) (76 - result.1.toNat.log2) ∧
    packet.halfUnits.toNat = result.1.toNat * 2^packet.shift / 2^52 ∧
    packet.sticky = (inputs.2.2 || decide (result.1.toNat * 2^packet.shift % 2^52 ≠ 0)) := by
  intro inputs result packet nonsevere nz marker
  let mask := graphicsLZAMask inputs.1 inputs.2.1
  let norm := graphicsNormalize result.1 mask sumExp
  have pred : (mask.toNat = 0 ∧ result.1.toNat = 1 ∧ sumExp ≤ 971) ∨
      (mask.toNat ≠ 0 ∧ mask.toNat.log2 ≤ result.1.toNat.log2 ∧
        result.1.toNat.log2 ≤ mask.toNat.log2 + 1) := by
    cases hs : sub
    · have hh := graphicsLZAMask_add large small distance largeNegative
        (by simpa only [result, inputs, hs] using nz)
      exact .inr (by simpa only [result, inputs, mask, hs] using hh)
    · have hz : (graphicsAlignedMagnitude inputs.1 inputs.2.1 true largeNegative inputs.2.2).2.2 =
          false := by simpa only [result, hs] using nonsevere
      have hm : (graphicsAlignedMagnitude inputs.1 inputs.2.1 true largeNegative inputs.2.2).1.toNat ≠
          0 := by simpa only [result, hs] using nz
      simp only [inputs, hs] at hz hm
      rcases graphicsLZAMask_subtract large small distance largeNegative hz hm with h | h
      · have hmOne : result.1.toNat = 1 := by simpa only [result, inputs, hs] using h.2
        exact .inl ⟨by simpa only [mask, inputs, hs] using h.1, hmOne, marker hs hmOne⟩
      · exact .inr (by simpa only [mask, result, inputs, hs] using h)
  have mValid : sumExp ≤ 971 ∨ mask.toNat ≠ 0 := pred.elim (fun h => .inl h.2.2) (fun h => .inr h.1)
  have bound : mask.toNat.log2 ≤ result.1.toNat.log2 ∧
        result.1.toNat.log2 ≤ mask.toNat.log2 + 1 := by
    rcases pred with ⟨hz, hm, _⟩ | ⟨_, h⟩
    · rw [hz, hm]; decide
    · exact h
  have shiftSpec := graphicsNormalize_correct result.1 mask sumExp nz inRange mValid bound
  have width := graphicsNormalize_word result.1 mask sumExp nz inRange mValid bound
  change norm.1.toNat = result.1.toNat * 2^(norm.2.2 + norm.2.1.toNat) at width
  have slice := graphicsRoundSlice_correct norm.1 norm.2.1 inputs.2.2 rfl result.1.toNat norm.2.2 width
  change packet.halfUnits.toNat = result.1.toNat * 2^norm.2.2 / 2^52 ∧
    packet.sticky = (inputs.2.2 || decide (result.1.toNat * 2^norm.2.2 % 2^52 ≠ 0)) at slice
  exact ⟨shiftSpec, slice⟩

private theorem graphicsScale_nat (k : Nat) : binaryScale (k : Int) = ((2^k : Nat) : Rat) := by
  simp [binaryScale, Rat.zpow_natCast]

private theorem graphicsOutput_halfUnits (units : Rat) (sumExp shift : Nat) :
    2 * ((units * binaryScale ((sumExp : Int) - 1098)) /
      binaryScale ((sumExp : Int) - 1045 - shift)) =
    units * ((2^shift : Nat) : Rat) / ((2^52 : Nat) : Rat) := by
  let u := binaryScale ((sumExp : Int) - 1098)
  let s := binaryScale ((sumExp : Int) - 1045 - shift)
  let p := ((2^shift : Nat) : Rat)
  let d := ((2^52 : Nat) : Rat)
  have ps : p * s = 2 * d * u := by
    dsimp only [p, s, d, u]
    rw [← graphicsScale_nat, ← graphicsScale_nat, ← binaryScale_add,
      show (2 : Rat) = binaryScale 1 by decide +kernel,
      ← binaryScale_add, ← binaryScale_add]
    congr 1
    omega
  have pp : p ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos _))
  have uPos := binaryScale_pos ((sumExp : Int) - 1098)
  have up : u ≠ 0 := Rat.ne_of_gt uPos
  have tp : (2 : Rat) ≠ 0 := by decide +kernel
  have inverse : s⁻¹ = p * (2 * d * u)⁻¹ := by
    rw [← ps, Rat.inv_mul_rev, ← Rat.mul_assoc, Rat.mul_comm p s⁻¹,
      Rat.mul_assoc, Rat.mul_inv_cancel _ pp, Rat.mul_one]
  change 2 * (units*u/s) = units*p/d
  rw [Rat.div_def, Rat.div_def, inverse, Rat.inv_mul_rev, Rat.inv_mul_rev]
  letI : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
  letI : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
  calc
    _ = (units * p * d⁻¹) * (u * u⁻¹) * (2 * (2 : Rat)⁻¹) := by ac_rfl
    _ = _ := by rw [Rat.mul_inv_cancel u up, Rat.mul_inv_cancel 2 tp, Rat.mul_one, Rat.mul_one]

/-- **Source:** Russinoff, §22.4, Lemmas 22.24–22.26.
**Definition:** Execute the rounding increment from the graphics packet.
**Rationale:** The half-unit coefficient and sticky flag encode the discarded fraction.
**Formalization:** Retain the exact rounded value on the selected grid for subsequent packing. -/
def graphicsRoundPacketValue (mode : RoundingMode) (sumExp : Nat)
    (packet : GraphicsRoundPacket) : Rounded :=
  let spacing := binaryScale ((sumExp : Int) - 1045 - packet.shift)
  Radix8.roundGuarded mode packet.negative spacing (packet.halfUnits.toNat, !packet.sticky)

/-- **Source:** Russinoff, §22.4, Lemmas 22.16, 22.19 and 22.24–22.26.
**Statement:** The hardware path's post-normalization packet rounds identically
to the exact aligned magnitude at its selected binade spacing.
**Proof:** The source slices extract the guard-grid quotient and its exactness.
If alignment discarded any tail, a shift of at most 52 makes the guard grid
at least as coarse as the original coefficient grid. Every point in that
original open unit interval then has the same guard-grid quotient and sticky.
**Formalization:** The theorem takes the alignment invariant in units of the
adder's grid. The exponent-side premises are the marker condition for a unit
magnitude and the bound on left shifts of an inexact alignment. -/
theorem graphicsRoundPacketValue_correct (mode : RoundingMode)
    (large small : BitVec 48) (distance sumExp : Nat) (sub largeNegative : Bool)
    (units : Rat) (inRange : 896 ≤ sumExp) :
    let inputs := graphicsAlignedAddends large small distance sub
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 sub largeNegative inputs.2.2
    let packet := graphicsRoundPacket large small distance sumExp sub largeNegative
    let magnitude := units * binaryScale ((sumExp : Int) - 1098)
    let spacing := binaryScale ((sumExp : Int) - 1045 - packet.shift)
    result.2.2 = false → result.1.toNat ≠ 0 →
      (sub = true → result.1.toNat = 1 → sumExp ≤ 971) →
      (inputs.2.2 = true → packet.shift ≤ 52) →
      (result.1.toNat : Rat) ≤ units → units < (result.1.toNat : Rat) + 1 →
      ((result.1.toNat : Rat) = units ↔ inputs.2.2 = false) →
    graphicsRoundPacketValue mode sumExp packet =
      roundGrid mode spacing (if result.2.1 then -magnitude else magnitude) := by
  intro inputs result packet magnitude spacing nonsevere nz marker keep lo hi exact
  let mask := graphicsLZAMask inputs.1 inputs.2.1
  let norm := graphicsNormalize result.1 mask sumExp
  have ⟨_, slice⟩ := graphicsRoundPacket_alignment large small distance sumExp sub largeNegative
    inRange nonsevere nz marker
  change packet.halfUnits.toNat = result.1.toNat * 2^norm.2.2 / 2^52 ∧
    packet.sticky = (inputs.2.2 || decide (result.1.toNat * 2^norm.2.2 % 2^52 ≠ 0)) at slice
  have half := graphicsHalfGrid_floor result.1.toNat norm.2.2 units inputs.2.2 lo hi exact keep
  let u := units * ((2^norm.2.2 : Nat) : Rat) / ((2^52 : Nat) : Rat)
  change u.floor = ((result.1.toNat * 2^norm.2.2 / 2^52 : Nat) : Int) ∧
    decide (u = (u.floor : Rat)) = !(inputs.2.2 || decide (result.1.toNat * 2^norm.2.2 % 2^52 ≠ 0)) at half
  have mp : 0 < magnitude :=
    Rat.mul_pos (Std.lt_of_lt_of_le (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero nz)) lo) (binaryScale_pos _)
  have sp : 0 < spacing := binaryScale_pos _
  have ratio : 2 * (magnitude / spacing) = u := graphicsOutput_halfUnits units sumExp norm.2.2
  have sound := Radix8.roundGuarded_correct mode result.2.1 spacing magnitude sp mp
  dsimp only at sound
  rw [ratio, half.2, half.1, ← slice.1, ← slice.2] at sound
  exact sound

private theorem graphicsPacketWindow (large small : BitVec 48) (distance sumExp : Nat)
    (sub largeNegative : Bool) (units : Rat) (inRange : 896 ≤ sumExp) :
    let inputs := graphicsAlignedAddends large small distance sub
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 sub largeNegative inputs.2.2
    let packet := graphicsRoundPacket large small distance sumExp sub largeNegative
    let magnitude := units * binaryScale ((sumExp : Int) - 1098)
    let halfStep := binaryScale ((sumExp : Int) - 1046 - packet.shift)
    result.2.2 = false → result.1.toNat ≠ 0 →
      (sub = true → result.1.toNat = 1 → sumExp ≤ 971) →
      (inputs.2.2 = true → packet.shift ≤ 52) →
      (result.1.toNat : Rat) ≤ units → units < (result.1.toNat : Rat) + 1 →
      ((result.1.toNat : Rat) = units ↔ inputs.2.2 = false) →
    (packet.halfUnits.toNat : Rat) * halfStep ≤ magnitude ∧
      magnitude < ((packet.halfUnits.toNat : Rat) + 1) * halfStep := by
  intro inputs result packet magnitude halfStep nonsevere nz marker keep lo hi exact
  have ⟨_, slice, _⟩ := graphicsRoundPacket_alignment large small distance sumExp sub
    largeNegative inRange nonsevere nz marker
  have half := (graphicsHalfGrid_floor result.1.toNat packet.shift units inputs.2.2 lo hi exact keep).1
  let n := (packet.halfUnits.toNat : Int)
  let q := units * ((2^packet.shift : Nat) : Rat) / ((2^52 : Nat) : Rat)
  have count : q.floor = n := by
    change q.floor = _ at half
    change q.floor = (packet.halfUnits.toNat : Int)
    change packet.halfUnits.toNat = result.1.toNat * 2^packet.shift / 2^52 at slice
    rw [slice]
    exact half
  have ratio := graphicsOutput_halfUnits units sumExp packet.shift
  change 2 * (magnitude / binaryScale ((sumExp : Int) - 1045 - packet.shift)) = q at ratio
  have twice : binaryScale ((sumExp : Int) - 1045 - packet.shift) = 2 * halfStep := by
    change binaryScale ((sumExp : Int) - 1045 - packet.shift) =
      2 * binaryScale ((sumExp : Int) - 1046 - packet.shift)
    rw [show (2 : Rat) = binaryScale 1 by decide +kernel, ← binaryScale_add]
    congr 1
    omega
  have p : 0 < halfStep := binaryScale_pos _
  have sp : halfStep ≠ 0 := Rat.ne_of_gt p
  have tp : (2 : Rat) ≠ 0 := by decide +kernel
  have cut : magnitude / halfStep = q := by
    rw [← ratio, twice, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    letI : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
    letI : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
    calc
      _ = (magnitude * halfStep⁻¹) * 1 := (Rat.mul_one _).symm
      _ = (magnitude * halfStep⁻¹) * (2*(2 : Rat)⁻¹) := by rw [Rat.mul_inv_cancel _ tp]
      _ = _ := by ac_rfl
  have small := Rat.floor_le q
  have large := Rat.lt_floor_add_one q
  rw [count, ← cut] at small large
  have factored : magnitude / halfStep * halfStep = magnitude := Rat.div_mul_cancel sp
  have lower := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt p)
  rw [factored] at lower
  refine ⟨?_, ?_⟩
  · simpa only [n, Rat.intCast_natCast] using lower
  · simpa only [n, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one] using
      (Rat.div_lt_iff p).mp large

private theorem graphicsSignedNumerator (n : Int) (negative : Bool) :
    (if negative ^^ decide (n < 0) then -(n.natAbs : Rat) else (n.natAbs : Rat)) =
      if negative then -(n : Rat) else (n : Rat) := by
  by_cases h : n < 0
  · have eq := congrArg (fun v : Int => (v : Rat)) (Int.eq_neg_natAbs_of_nonpos (Int.le_of_lt h))
    simp only [Rat.intCast_neg, Rat.intCast_natCast] at eq
    rw [eq]
    cases negative <;> simp [h, Rat.neg_neg]
  · have eq := congrArg (fun v : Int => (v : Rat)) (Int.eq_natAbs_of_nonneg (Int.not_lt.mp h))
    simp only [Rat.intCast_natCast] at eq
    rw [eq]
    cases negative <;> simp [h]

/-- **Source:** Russinoff, §22.4, Lemmas 22.11–22.19 and 22.24–22.26.
**Statement:** From two prepared aligned-add inputs through the rounding increment,
the graphics datapath rounds their exact scaled signed sum on the spacing
selected by normalization. The retained slice bounds the exact magnitude
on the guard grid, and the sign matches that of the nonzero sum.
**Proof:** Derive the retained-coefficient interval and sign from the exact
fine-grid integer. Apply the post-normalization packet theorem and interpret
the signed integer at the input exponents' common weight.
**Formalization:** The larger biased exponent is selected by the caller. The
nonsevere nonzero branch uses the two exponent-side premises for the marker
and sticky, and its rebased exponent is related to the biased exponent and
scale without wrapping. -/
theorem graphicsPrepared_details (mode : RoundingMode) (large small : BitVec 48)
    (largeExponent smallExponent scale : Int) (sub largeNegative : Bool) (sumExp : Nat)
    (ordered : smallExponent ≤ largeExponent)
    (rebased : (sumExp : Int) = scale + largeExponent + 794) (inRange : 896 ≤ sumExp) :
    let distance := (largeExponent - smallExponent).toNat
    let inputs := graphicsAlignedAddends large small distance sub
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 sub largeNegative inputs.2.2
    let packet := graphicsRoundPacket large small distance sumExp sub largeNegative
    let p := (large.toNat : Rat) * binaryScale (scale + largeExponent - 302)
    let c := (small.toNat : Rat) * binaryScale (scale + smallExponent - 302)
    let sum := if largeNegative then -(if sub then p - c else p + c)
      else (if sub then p - c else p + c)
    result.2.2 = false → result.1.toNat ≠ 0 →
      (sub = true → result.1.toNat = 1 → sumExp ≤ 971) →
      (inputs.2.2 = true → packet.shift ≤ 52) →
    let halfStep := binaryScale ((sumExp : Int) - 1046 - packet.shift)
    (graphicsRoundPacketValue mode sumExp packet =
      roundGrid mode (binaryScale ((sumExp : Int) - 1045 - packet.shift)) sum) ∧
    ((packet.halfUnits.toNat : Rat) * halfStep ≤ sum.abs ∧
      sum.abs < ((packet.halfUnits.toNat : Rat) + 1) * halfStep) ∧
    sum ≠ 0 ∧ packet.negative = decide (sum < 0) := by
  intro distance inputs result packet p c sum nonsevere nz marker keep
  let weight := 2^distance
  let numerator : Int := if sub then ((4 * large.toNat * weight : Nat) : Int) - (4 * small.toNat)
    else ((4 * large.toNat * weight + 4 * small.toNat : Nat) : Int)
  let units := (numerator.natAbs : Rat) / (weight : Rat)
  have hp := Rat.natCast_pos.mpr (Nat.two_pow_pos distance)
  have cert := graphicsAlignedMagnitude_correct large small distance sub largeNegative
  change (if result.2.2 then 0 else result.1.toNat) * weight ≤ numerator.natAbs ∧
    numerator.natAbs < ((if result.2.2 then 0 else result.1.toNat) + 1) * weight ∧
    ((if result.2.2 then 0 else result.1.toNat) * weight = numerator.natAbs ↔ inputs.2.2 = false) ∧
    (numerator ≠ 0 → result.2.1 = (largeNegative ^^ decide (numerator < 0))) at cert
  rw [nonsevere, ite_eq_right Bool.false_ne_true] at cert
  obtain ⟨lo, hi, exact, sign⟩ := cert
  have loR : (result.1.toNat : Rat) ≤ units := by
    apply Rat.not_lt.mp
    intro h
    have strict := (Rat.div_lt_iff hp).mp h
    rw [← Rat.natCast_mul] at strict
    exact (Rat.not_lt.mpr (Rat.natCast_le_natCast.mpr lo)) strict
  have hiR : units < (result.1.toNat : Rat) + 1 := by
    apply (Rat.div_lt_iff hp).mpr
    simpa only [Rat.natCast_add, Rat.natCast_ofNat, Rat.natCast_mul] using
      Rat.natCast_lt_natCast.mpr hi
  have exactR : (result.1.toNat : Rat) = units ↔ inputs.2.2 = false := by
    constructor
    · intro eq
      have mul := congrArg (· * (weight : Rat)) eq
      rw [Rat.div_mul_cancel (Rat.ne_of_gt hp), ← Rat.natCast_mul] at mul
      exact exact.mp (Rat.natCast_inj.mp mul)
    · intro clear
      have eq := exact.mpr clear
      change _ = (numerator.natAbs : Rat) / (weight : Rat)
      rw [← eq, Rat.natCast_mul, Rat.mul_div_cancel (Rat.ne_of_gt hp)]
  have hw : binaryScale ((sumExp : Int) - 1098) =
      (weight : Rat) * binaryScale (scale + smallExponent - 304) := by
    rw [← graphicsScale_nat, ← binaryScale_add, rebased]
    congr 1
    change (scale + largeExponent + 794 - 1098) =
      ((largeExponent - smallExponent).toNat : Int) + (scale + smallExponent - 304)
    omega
  have mag : units * binaryScale ((sumExp : Int) - 1098) =
      (numerator.natAbs : Rat) * binaryScale (scale + smallExponent - 304) := by
    rw [hw, ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  have value := graphicsAlignment_value large small sub largeNegative largeExponent smallExponent scale ordered
  change (if largeNegative then -(numerator : Rat) else (numerator : Rat)) *
    binaryScale (scale + smallExponent - 304) = sum at value
  have numNz : numerator ≠ 0 := by
    intro eq
    have wpos : 0 < weight := Nat.two_pow_pos distance
    have mpos : 0 < result.1.toNat := Nat.pos_of_ne_zero nz
    have sumPos := Nat.mul_pos mpos wpos
    simp only [eq, Int.natAbs_zero] at lo
    omega
  have signed : (if result.2.1 then -(units * binaryScale ((sumExp : Int) - 1098))
      else units * binaryScale ((sumExp : Int) - 1098)) = sum := by
    have factor (b : Bool) (x y : Rat) :
        (if b then -(x*y) else x*y) = (if b then -x else x) * y := by
      cases b <;> simp [Rat.neg_mul]
    rw [mag, sign numNz, factor, graphicsSignedNumerator, value]
  have rounding := graphicsRoundPacketValue_correct mode large small distance sumExp sub largeNegative
    units inRange nonsevere nz marker keep loR hiR exactR
  rw [signed] at rounding

  have window := graphicsPacketWindow large small distance sumExp sub largeNegative units
    inRange nonsevere nz marker keep loR hiR exactR
  let magnitude := units * binaryScale ((sumExp : Int) - 1098)
  have mpos : 0 < magnitude := Rat.mul_pos
    (Std.lt_of_lt_of_le (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero nz)) loR) (binaryScale_pos _)
  have abs : sum.abs = magnitude := by
    rw [← signed]
    change (if result.2.1 then -magnitude else magnitude).abs = magnitude
    cases result.2.1 <;> simp [Rat.abs_of_nonneg (Rat.le_of_lt mpos)]
  refine ⟨rounding,by simpa only [abs] using window,?_,?_⟩
  · intro zero
    rw [zero,Rat.abs_zero] at abs
    exact (Rat.ne_of_gt mpos) abs.symm
  · change result.2.1 = decide (sum < 0)
    rw [← signed]
    change result.2.1 = decide ((if result.2.1 then -magnitude else magnitude) < 0)
    cases result.2.1
    · simp only [Bool.false_eq_true,ite_false]
      exact (decide_eq_false (Rat.not_lt.mpr (Rat.le_of_lt mpos))).symm
    · simp only [ite_true]
      exact (decide_eq_true (by grind : -magnitude < 0)).symm

/-- **Source:** Russinoff, §22.4, Lemmas 22.11–22.19 and 22.24–22.26.
**Statement:** From two prepared aligned-add inputs through the rounding increment,
the graphics datapath rounds their exact scaled signed sum on the spacing
selected by normalization. The retained slice bounds the exact magnitude
on the guard grid.
**Proof:** Derive the retained-coefficient interval and sign from the exact
fine-grid integer. Apply the post-normalization packet theorem and interpret
the signed integer at the input exponents' common weight.
**Formalization:** The larger biased exponent is selected by the caller. The
nonsevere nonzero branch uses the two exponent-side premises for the marker
and sticky, and its rebased exponent is related to the biased exponent and
scale without wrapping. -/
theorem graphicsPrepared_result (mode : RoundingMode) (large small : BitVec 48)
    (largeExponent smallExponent scale : Int) (sub largeNegative : Bool) (sumExp : Nat)
    (ordered : smallExponent ≤ largeExponent)
    (rebased : (sumExp : Int) = scale + largeExponent + 794) (inRange : 896 ≤ sumExp) :
    let distance := (largeExponent - smallExponent).toNat
    let inputs := graphicsAlignedAddends large small distance sub
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 sub largeNegative inputs.2.2
    let packet := graphicsRoundPacket large small distance sumExp sub largeNegative
    let p := (large.toNat : Rat) * binaryScale (scale + largeExponent - 302)
    let c := (small.toNat : Rat) * binaryScale (scale + smallExponent - 302)
    let sum := if largeNegative then -(if sub then p - c else p + c)
      else (if sub then p - c else p + c)
    result.2.2 = false → result.1.toNat ≠ 0 →
      (sub = true → result.1.toNat = 1 → sumExp ≤ 971) →
      (inputs.2.2 = true → packet.shift ≤ 52) →
    let halfStep := binaryScale ((sumExp : Int) - 1046 - packet.shift)
    (graphicsRoundPacketValue mode sumExp packet =
      roundGrid mode (binaryScale ((sumExp : Int) - 1045 - packet.shift)) sum) ∧
    (packet.halfUnits.toNat : Rat) * halfStep ≤ sum.abs ∧
      sum.abs < ((packet.halfUnits.toNat : Rat) + 1) * halfStep := by
  intro distance inputs result packet p c sum nonsevere nz marker keep
  obtain ⟨round,bounds,_,_⟩ := graphicsPrepared_details mode large small largeExponent
    smallExponent scale sub largeNegative sumExp ordered rebased inRange nonsevere nz marker keep
  exact ⟨round,bounds⟩

/-- **Source:** Russinoff, §22.4, Lemmas 22.11–22.19 and 22.24–22.26.
**Statement:** From two prepared aligned-add inputs through the rounding increment,
the graphics datapath rounds their exact scaled signed sum on the spacing
selected by normalization.
**Proof:** Derive the retained-coefficient interval and sign from the exact
fine-grid integer. Apply the post-normalization packet theorem and interpret
the signed integer at the input exponents' common weight.
**Formalization:** The larger biased exponent is selected by the caller. The
nonsevere nonzero branch uses the two exponent-side premises for the marker
and sticky, and its rebased exponent is related to the biased exponent and
scale without wrapping. -/
theorem graphicsPrepared_roundGrid (mode : RoundingMode) (large small : BitVec 48)
    (largeExponent smallExponent scale : Int) (sub largeNegative : Bool) (sumExp : Nat)
    (ordered : smallExponent ≤ largeExponent)
    (rebased : (sumExp : Int) = scale + largeExponent + 794) (inRange : 896 ≤ sumExp) :
    let distance := (largeExponent - smallExponent).toNat
    let inputs := graphicsAlignedAddends large small distance sub
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 sub largeNegative inputs.2.2
    let packet := graphicsRoundPacket large small distance sumExp sub largeNegative
    let p := (large.toNat : Rat) * binaryScale (scale + largeExponent - 302)
    let c := (small.toNat : Rat) * binaryScale (scale + smallExponent - 302)
    let sum := if largeNegative then -(if sub then p - c else p + c)
      else (if sub then p - c else p + c)
    result.2.2 = false → result.1.toNat ≠ 0 →
      (sub = true → result.1.toNat = 1 → sumExp ≤ 971) →
      (inputs.2.2 = true → packet.shift ≤ 52) →
    graphicsRoundPacketValue mode sumExp packet =
      roundGrid mode (binaryScale ((sumExp : Int) - 1045 - packet.shift)) sum := by
  intro distance inputs result packet p c sum nonsevere nz marker keep
  exact (graphicsPrepared_result mode large small largeExponent smallExponent scale sub
    largeNegative sumExp ordered rebased inRange nonsevere nz marker keep).1

/-!
## Packing the selected grid

The companion code increments the assembled word, so a carry from the
fraction updates the exponent. This includes the carry from the largest
subnormal to the smallest normal. The packing theorem compares that
word with the exact encoder when the increment leaves a finite result.
-/

/-- **Source:** Russinoff, §22.4 and the companion `computeInc`.
**Definition:** The source rounding increment of the retained coefficient.
**Rationale:** Use the guard, sticky, retained parity and sign.
**Formalization:** Reuse the Chapter 6 Boolean increment rule. -/
def graphicsPacketIncrement (mode : RoundingMode) (p : GraphicsRoundPacket) : Bool :=
  roundIncrement mode p.negative (decide (p.halfUnits.toNat / 2 % 2 = 1))
    (decide (p.halfUnits.toNat % 2 = 1)) p.sticky

/-- **Source:** Russinoff, §22.4, Lemma 22.22.
**Definition:** The biased output exponent before the word increment.
**Rationale:** The shifted leading bit distinguishes the normal and subnormal paths.
**Formalization:** Apply the exponent rebiasing on the normal path and select zero
on the subnormal path. -/
def graphicsPacketExponent (sumExp : Nat) (p : GraphicsRoundPacket) : Nat :=
  if 2^24 ≤ p.halfUnits.toNat then sumExp - p.shift - 895 else 0

/-- **Source:** Russinoff, §22.4, Lemmas 22.21–22.23 and the companion `fadd32`.
**Definition:** Pack the sign, biased exponent, and fraction, then increment the complete word.
**Rationale:** A one-bit rounding carry from the fraction can enter the exponent.
**Formalization:** The exponent zero branch keeps the subnormal encoding and the
implicit leading bit is removed from the stored fraction. -/
def graphicsPack (mode : RoundingMode) (sumExp : Nat) (p : GraphicsRoundPacket) : BitVec 32 :=
  let exponent := graphicsPacketExponent sumExp p
  let fraction := p.halfUnits.toNat / 2 % 2^23
  let inc := (graphicsPacketIncrement mode p).toNat
  BitVec.ofNat 32 (p.negative.toNat * 2^31 + exponent * 2^23 + fraction + inc)

private def graphicsFields (sign : Bool) (e f : Nat) : Fields singleFormat :=
  ⟨sign, BitVec.ofNat 8 e, BitVec.ofNat 23 f⟩

private theorem graphicsFields_decode (sign : Bool) (e f : Nat) (he : e < 255) (hf : f < 2^23) :
    let z := graphicsFields sign e f
    let m := if e = 0 then f else 2^23 + f
    let u := if e = 0 then (-149 : Int) else (e : Int) - 150
    let mag := (m : Rat) * binaryScale u
    decodeFinite z = some (sign, if sign then -mag else mag) ∧ canonicalize z = z := by
  let z := graphicsFields sign e f
  have en : z.exponent.toNat = e := by
    change (BitVec.ofNat 8 e).toNat = e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have fn : z.significand.toNat = f := by
    change (BitVec.ofNat 23 f).toNat = f
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]
  have width : singleFormat.explicit = false := rfl
  have maxNe : z.exponent ≠ BitVec.allOnes singleFormat.exponentWidth := by
    intro h
    rw [h, BitVec.toNat_allOnes] at en
    change 255 = e at en
    omega
  change decodeFinite z = _ ∧ canonicalize z = z
  by_cases hz : e = 0
  · have ez : z.exponent = 0#singleFormat.exponentWidth := BitVec.eq_of_toNat_eq (by rw [en, hz, BitVec.toNat_zero])
    by_cases fz : f = 0
    · have fz' : z.significand = 0#singleFormat.significandWidth := BitVec.eq_of_toNat_eq (by rw [fn, fz, BitVec.toNat_zero])
      have cls : classify z = .zero := by unfold classify; simp [ez, fz', width]
      simp only [decodeFinite, cls, canonicalize, reduceCtorEq, ite_false, hz, ite_true, fz,
        show ((0 : Nat) : Rat) = 0 by rfl, Rat.zero_mul, Rat.neg_zero, and_true]
      cases sign <;> rfl
    · have fnz : z.significand ≠ 0#singleFormat.significandWidth := by
        intro hh
        rw [hh] at fn
        change 0 = f at fn
        exact fz fn.symm
      have cls : classify z = .denormal := by unfold classify; simp [ez, fnz, width]
      simp only [decodeFinite, cls, canonicalize, reduceCtorEq, ite_false, hz, ite_true, and_true]
      change some (sign, if sign then -((z.significand.toNat : Rat) * binaryScale (-149))
        else (z.significand.toNat : Rat) * binaryScale (-149)) = _
      rw [fn]
  · have enz : z.exponent ≠ 0#singleFormat.exponentWidth := by
      intro hh
      rw [hh] at en
      change 0 = e at en
      exact hz en.symm
    have cls : classify z = .normal := by
      unfold classify
      simp only [ite_false, width, Bool.false_and, Bool.false_eq_true]
      split
      · rename_i h
        exact False.elim (enz h)
      · split
        · rename_i h
          change z.exponent = BitVec.allOnes singleFormat.exponentWidth at h
          exact False.elim (maxNe h)
        · rfl
    simp only [decodeFinite, cls, canonicalize, reduceCtorEq, ite_false, hz, and_true]
    change some (sign,
      if sign then -(((2^23 + (z.significand.setWidth 23).toNat : Nat) : Rat) *
        binaryScale ((z.exponent.toNat : Int) - 127 + 1 - 24))
      else ((2^23 + (z.significand.setWidth 23).toNat : Nat) : Rat) *
        binaryScale ((z.exponent.toNat : Int) - 127 + 1 - 24)) = _
    rw [BitVec.toNat_setWidth_of_le (by decide : singleFormat.significandWidth ≤ 23), fn, en,
      show ((e : Int) - 127 + 1 - 24) = (e : Int) - 150 by omega]

private theorem graphicsFields_pack (sign : Bool) (e f : Nat) (he : e < 256) (hf : f < 2^23) :
    (packFields (graphicsFields sign e f) : BitVec 32) =
      BitVec.ofNat 32 (sign.toNat * 2^31 + e * 2^23 + f) := by
  apply BitVec.eq_of_toNat_eq
  have fit : sign.toNat * 2^31 + e * 2^23 + f < 2^32 := by
    cases sign <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.one_mul,
      Nat.zero_add] <;> omega
  change (BitVec.cons sign (BitVec.ofNat 8 e ++ BitVec.ofNat 23 f)).toNat = _
  rw [BitVec.toNat_cons, BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hf]
  erw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have bound : e * 2^23 + f < 255 * 2^23 + 2^23 :=
    Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (2^23) (Nat.le_of_lt_succ he)) hf
  have h : e * 2^23 + f < 2^31 := bound
  rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]
  simp only [Nat.add_assoc]

/-- **Source:** Russinoff Lemma 22.26, rounded retained coefficient.
**Statement:** The packet's rounded magnitude is its retained index plus the increment at the selected binary spacing.
**Proof:** Unpack the half-unit index into the retained index and guard bit.
**Formalization:** The rounded value remains exact even when it exceeds the largest finite word. -/
theorem graphicsRoundPacketValue_index (mode : RoundingMode) (sumExp : Nat)
    (p : GraphicsRoundPacket) :
    let rounded := p.halfUnits.toNat / 2 + (graphicsPacketIncrement mode p).toNat
    let mag := (rounded : Rat) * binaryScale ((sumExp : Int) - 1045 - p.shift)
    (graphicsRoundPacketValue mode sumExp p).value = if p.negative then -mag else mag := by
  simp only [graphicsRoundPacketValue, Radix8.roundGuarded, graphicsPacketIncrement,
    Bool.not_not]
  let k := p.halfUnits.toNat
  have d : (k : Int) / 2 = ((k / 2 : Nat) : Int) := (Int.natCast_ediv k 2).symm
  have rem (n : Nat) : (n : Int) % 2 = ((n % 2 : Nat) : Int) := (Int.natCast_emod n 2).symm
  have cmp (n : Nat) : decide ((n : Int) = 1) = decide (n = 1) := by
    by_cases hn : n = 1
    · subst n; decide
    · rw [decide_eq_false (show ¬(n : Int) = 1 by omega), decide_eq_false hn]
  rw [d, rem, rem, cmp, cmp, ← Int.natCast_add, Rat.intCast_natCast]

private theorem graphicsPack_carry (e f inc : Nat) :
    let nextE := e + (f + inc) / 2^23
    let nextF := (f + inc) % 2^23
    nextE * 2^23 + nextF = e * 2^23 + f + inc := by
  simp only [Nat.add_mul]
  have split := Nat.mod_add_div (f+inc) (2^23)
  rw [Nat.mul_comm (2^23)] at split
  omega

/-- **Source:** Russinoff, §22.4, Lemmas 22.22–22.23 and 22.26–22.28.
**Statement:** Incrementing the source-format output word encodes the rounded
packet value when the post-increment exponent is finite.
**Proof:** Split the fraction increment into its carry and low bits. Interpret
the assembled fields at the new exponent, including the transition from
the largest subnormal and the carry to the next normal binade.
**Formalization:** The starting exponent determines the packet's spacing. The
finite case excludes a carry to the special all-ones exponent. -/
theorem graphicsPack_correct (mode : RoundingMode) (sumExp : Nat) (p : GraphicsRoundPacket)
    (clamp : p.halfUnits.toNat < 2^24 → sumExp - p.shift = 896)
    (floorExp : 896 ≤ sumExp - p.shift)
    (finite : graphicsPacketExponent sumExp p +
      (p.halfUnits.toNat / 2 % 2^23 + (graphicsPacketIncrement mode p).toNat) / 2^23 < 255) :
    some (graphicsPack mode sumExp p) = (encodeFinite singleFormat p.negative
      (graphicsRoundPacketValue mode sumExp p).value).map packFields := by
  let e := graphicsPacketExponent sumExp p
  let r := p.halfUnits.toNat / 2
  let f := r % 2^23
  let inc := (graphicsPacketIncrement mode p).toNat
  let carry := (f + inc) / 2^23
  let outE := e + carry
  let outF := (f + inc) % 2^23
  let oldUnit := (sumExp : Int) - 1045 - p.shift
  let newUnit := if outE = 0 then (-149 : Int) else (outE : Int) - 150
  let newCoeff := if outE = 0 then outF else 2^23 + outF
  have hf : f < 2^23 := Nat.mod_lt _ (by decide)
  have hi : inc ≤ 1 := by dsimp [inc]; cases graphicsPacketIncrement mode p <;> decide
  have outF_fit : outF < 2^23 := Nat.mod_lt _ (by decide)
  have sumFit := p.halfUnits.isLt
  have edge : e = 0 ↔ p.halfUnits.toNat < 2^24 := by
    dsimp only [e, graphicsPacketExponent]
    split <;> omega
  have oldGrid : oldUnit = if e = 0 then -149 else (e : Int) - 150 := by
    by_cases hz : e = 0
    · rw [ite_eq_left hz]
      have hc := clamp (edge.mp hz)
      dsimp [oldUnit]
      omega
    · rw [ite_eq_right hz]
      have pos : 2^24 ≤ p.halfUnits.toNat := by exact Nat.le_of_not_lt (fun h => hz (edge.mpr h))
      have val : e = sumExp - p.shift - 895 := by
        simp only [e, graphicsPacketExponent, pos, ite_true]
      dsimp [oldUnit]
      omega
  have incSum : carry * 2^23 + outF = f + inc := by
    have h := Nat.mod_add_div (f+inc) (2^23)
    change outF + 2^23 * carry = _ at h
    omega
  have cp : carry ≤ 1 := by
    dsimp only [carry]
    omega
  have coeffRepr : r = if e = 0 then f else 2^23 + f := by
    by_cases h : e = 0
    · have tiny := edge.mp h
      have below : r < 2^23 := by dsimp [r]; omega
      rw [ite_eq_left h, show f = r from Nat.mod_eq_of_lt below]
    · have wide : 2^24 ≤ p.halfUnits.toNat := Nat.le_of_not_lt (fun hh => h (edge.mpr hh))
      have once : 2^23 ≤ r ∧ r < 2 * 2^23 := by dsimp [r]; omega
      have orig := Nat.mod_add_div r (2^23)
      change f + 2^23 * (r / 2^23) = r at orig
      rw [ite_eq_right h]
      omega
  have val : (newCoeff : Rat) * binaryScale newUnit = ((r + inc : Nat) : Rat) * binaryScale oldUnit := by
    by_cases hc : carry = 0
    · have ee : outE = e := by dsimp [outE]; omega
      have ff : outF = f + inc := by omega
      have ueq : newUnit = oldUnit := by dsimp only [newUnit]; rw [ee, oldGrid]
      have ceq : newCoeff = r + inc := by
        dsimp only [newCoeff]
        rw [ee, ff, coeffRepr]
        split <;> omega
      rw [ueq, ceq]
    · have cOne : carry = 1 := by omega
      have atTop : f + inc = 2^23 := by omega
      have ff : outF = 0 := by omega
      have ee : outE = e + 1 := by dsimp only [outE]; omega
      have nz : outE ≠ 0 := by omega
      dsimp only [newCoeff, newUnit]
      rw [ite_eq_right nz, ite_eq_right nz, ff, Nat.add_zero]
      by_cases he : e = 0
      · have grid : (outE : Int) - 150 = oldUnit := by rw [oldGrid, ite_eq_left he, ee, he]; decide
        rw [grid, coeffRepr, ite_eq_left he, atTop]
      · have half : (outE : Int) - 150 = oldUnit + 1 := by rw [oldGrid, ite_eq_right he, ee]; omega
        have dble : r + inc = 2^24 := by rw [coeffRepr, ite_eq_right he]; omega
        rw [half, dble, ← graphicsScale_nat, ← graphicsScale_nat, ← binaryScale_add, ← binaryScale_add]
        congr 1
        omega
  change outE < 255 at finite
  obtain ⟨decode, canonical⟩ := graphicsFields_decode p.negative outE outF finite outF_fit
  change decodeFinite (graphicsFields p.negative outE outF) =
    some (p.negative, if p.negative then -((newCoeff : Rat) * binaryScale newUnit)
      else (newCoeff : Rat) * binaryScale newUnit) at decode
  rw [val, ← graphicsRoundPacketValue_index] at decode
  have code := encodeFinite_roundTrip _ _ _ decode
  rw [canonical] at code
  have identity := graphicsPack_carry e f inc
  change outE * 2^23 + outF = e * 2^23 + f + inc at identity
  rw [code]
  change some (BitVec.ofNat 32 (p.negative.toNat * 2^31 + e * 2^23 + f + inc)) =
    some (packFields (graphicsFields p.negative outE outF))
  have pack := graphicsFields_pack p.negative outE outF (by omega) outF_fit
  have eq : p.negative.toNat * 2^31 + e * 2^23 + f + inc =
      p.negative.toNat * 2^31 + outE * 2^23 + outF := by
    calc
      _ = p.negative.toNat * 2^31 + (e * 2^23 + f + inc) := by simp only [Nat.add_assoc]
      _ = p.negative.toNat * 2^31 + (outE * 2^23 + outF) := congrArg (_ + ·) identity.symm
      _ = _ := by simp only [Nat.add_assoc]
  exact congrArg some ((congrArg (BitVec.ofNat 32) eq).trans pack.symm)

/-- **Source:** Russinoff, §22.4, Lemmas 22.19 and 22.22.
**Statement:** The corrected shift never takes the biased exponent below the
subnormal clamp, and a packet without a leading normal bit lies at that clamp.
**Proof:** The shift is the smaller of the exponent limit and the distance to
bit 76. If it is determined by the leading index, the slice must contain bit 76.
**Formalization:** Test the leading normal bit by comparing the 25-bit guard
coefficient with $2^{24}$. -/
theorem graphicsRoundPacket_exponentClamp (large small : BitVec 48) (distance sumExp : Nat)
    (sub largeNegative : Bool) (inRange : 896 ≤ sumExp) :
    let inputs := graphicsAlignedAddends large small distance sub
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 sub largeNegative inputs.2.2
    let packet := graphicsRoundPacket large small distance sumExp sub largeNegative
    result.2.2 = false → result.1.toNat ≠ 0 →
      (sub = true → result.1.toNat = 1 → sumExp ≤ 971) →
    896 ≤ sumExp - packet.shift ∧ (packet.halfUnits.toNat < 2^24 → sumExp - packet.shift = 896) := by
  intro inputs result packet nonsevere nz marker
  have ⟨shiftEq, sliceEq, _⟩ := graphicsRoundPacket_alignment large small distance sumExp sub
    largeNegative inRange nonsevere nz marker
  let m := result.1.toNat
  change packet.shift = min (sumExp - 896) (76 - m.log2) at shiftEq
  change packet.halfUnits.toNat = m * 2^packet.shift / 2^52 at sliceEq
  have floorExp : 896 ≤ sumExp - packet.shift := by
    have bound := Nat.min_le_left (sumExp - 896) (76 - m.log2)
    omega
  have clamp : packet.halfUnits.toNat < 2^24 → sumExp - packet.shift = 896 := by
    intro low
    have hi : m.log2 < 51 := (Nat.log2_lt nz).mpr result.1.isLt
    by_cases choice : sumExp - 896 ≤ 76 - m.log2
    · rw [Nat.min_eq_left choice] at shiftEq
      omega
    · rw [Nat.min_eq_right (by omega : 76 - m.log2 ≤ sumExp - 896)] at shiftEq
      have pow := (Nat.le_log2 nz).mp (Nat.le_refl m.log2)
      have scaled := Nat.mul_le_mul_right (2^packet.shift) pow
      rw [← Nat.pow_add, show m.log2 + packet.shift = 76 by omega] at scaled
      have quot := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 52)).mp (sliceEq ▸ low)
      exact False.elim ((Nat.not_lt_of_ge scaled) quot)
  exact ⟨floorExp, clamp⟩

/-- **Source:** Russinoff, §22.4, Lemmas 22.11–22.28, finite normalized path.
**Statement:** The packed output of the prepared graphics adder agrees with
encoding its exact scaled signed sum rounded on the selected grid.
**Proof:** The predictor and exponent clamp determine the shift and imply
the subnormal encoding condition. Apply the exact aligned arithmetic
theorem and the finite word-pack increment theorem.
**Formalization:** The premises isolate the nonsevere path, the two bounds
used for the normalization marker and inexact tails, and the case that
rounding leaves a finite result. -/
theorem graphicsPrepared_pack (mode : RoundingMode) (large small : BitVec 48)
    (largeExponent smallExponent scale : Int) (sub largeNegative : Bool) (sumExp : Nat)
    (ordered : smallExponent ≤ largeExponent)
    (rebased : (sumExp : Int) = scale + largeExponent + 794) (inRange : 896 ≤ sumExp) :
    let distance := (largeExponent - smallExponent).toNat
    let inputs := graphicsAlignedAddends large small distance sub
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 sub largeNegative inputs.2.2
    let packet := graphicsRoundPacket large small distance sumExp sub largeNegative
    let p := (large.toNat : Rat) * binaryScale (scale + largeExponent - 302)
    let c := (small.toNat : Rat) * binaryScale (scale + smallExponent - 302)
    let sum := if largeNegative then -(if sub then p - c else p + c)
      else (if sub then p - c else p + c)
    result.2.2 = false → result.1.toNat ≠ 0 →
      (sub = true → result.1.toNat = 1 → sumExp ≤ 971) →
      (inputs.2.2 = true → packet.shift ≤ 52) →
      graphicsPacketExponent sumExp packet +
        (packet.halfUnits.toNat / 2 % 2^23 + (graphicsPacketIncrement mode packet).toNat) / 2^23 < 255 →
    some (graphicsPack mode sumExp packet) = (encodeFinite singleFormat packet.negative
      (roundGrid mode (binaryScale ((sumExp : Int) - 1045 - packet.shift)) sum).value).map packFields := by
  intro distance inputs result packet p c sum nonsevere nz marker keep finite
  have ⟨floorExp, clamp⟩ := graphicsRoundPacket_exponentClamp large small distance sumExp sub
    largeNegative inRange nonsevere nz marker
  have exact := graphicsPrepared_roundGrid mode large small largeExponent smallExponent scale sub
    largeNegative sumExp ordered rebased inRange nonsevere nz marker keep
  have packed := graphicsPack_correct mode sumExp packet clamp floorExp finite
  rwa [exact] at packed

/-- **Source:** Russinoff, §22.4, Lemmas 22.17 and 22.19.
**Statement:** The same-sign path is nonsevere and needs at most 28 left shifts
when the selected first coefficient is at least $2^{46}$.
**Proof:** Its retained sum is at least four times the first coefficient,
so its leading bit is at or above 48.
**Formalization:** This supplies the normalization and inexact-shift premises
for a same-sign binary32 addition with normal source operands. -/
theorem graphicsRoundPacket_normalAdd_bounds (large small : BitVec 48) (distance sumExp : Nat)
    (negative : Bool) (inRange : 896 ≤ sumExp) (largeNormal : 2^46 ≤ large.toNat) :
    let inputs := graphicsAlignedAddends large small distance false
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 false negative inputs.2.2
    let packet := graphicsRoundPacket large small distance sumExp false negative
    result.2.2 = false ∧ result.1.toNat ≠ 0 ∧ packet.negative = negative ∧ packet.shift ≤ 28 := by
  intro inputs result packet
  obtain ⟨mag, sign, severe⟩ := graphicsAlignedMagnitude_add large small distance negative
  have lower : 2^48 ≤ result.1.toNat := by
    change result.1.toNat = _ at mag
    rw [mag]
    exact Nat.le_trans (Nat.mul_le_mul_left 4 largeNormal) (Nat.le_add_right ..)
  have nz : result.1.toNat ≠ 0 := by omega
  have bounds := graphicsRoundPacket_alignment large small distance sumExp false negative
    inRange severe nz (fun h => False.elim (Bool.false_ne_true h))
  change packet.shift = min (sumExp - 896) (76 - result.1.toNat.log2) ∧ _ at bounds
  have index := (Nat.le_log2 nz).mpr lower
  have choose := Nat.min_le_right (sumExp - 896) (76 - result.1.toNat.log2)
  exact ⟨severe, nz, sign, by omega⟩

/-!
## From the aligned words to an encoding

Prepare two unsigned significands of $2^{47}$ with the biased exponent
255 for both and external shift zero. Each represents $1$. The rebased
exponent is 1049. The output packet retains the leading bit of the
sum with guard and sticky clear, and the packed word is `0x40000000`
(binary32 for $2$). The source-sized preparation and normalization
functions do the work in this example.

```lean
import FormalArithmetic.Datapath.GraphicsOutput
open FormalArithmetic.Datapath

def graphicsTwoPacket := graphicsRoundPacket 0x800000000000 0x800000000000 0 1049 false false
#eval graphicsTwoPacket
#eval graphicsPack .nearestEven 1049 graphicsTwoPacket
```
-/

end FormalArithmetic.Datapath
