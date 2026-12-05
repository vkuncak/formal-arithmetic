import FormalArithmetic.Datapath.Add64
import FormalArithmetic.Datapath.NearFar64

/-!
# A two-cycle binary64 rounding contract

What must survive the first clock edge for the second to round correctly?
The bounded alignment and cancellation logic hands over the sign, the
leading bits of the magnitude, their binary weight, and a sticky bit. On
the second edge the Arm rounder chooses the normal or subnormal grid and
produces the encoded data and status.

When alignment was exact, the packet denotes the exact sum. If it lost a
tail, the sum lies strictly between the packet's coefficient and the next
integer on that grid. A positive retained coefficient fixes the binade of
every point in this interval. If the eventual rounding step spans at least
two packet units, all these points give the same retained bits, guard,
sticky, and final encoding. This is the admission contract of the bounded
finite path used here.
-/

set_option autoImplicit false

namespace FormalArithmetic.Datapath.NearFar64

open FormalArithmetic.Float
open FormalArithmetic.ISA

private abbrev minimum : Int := Arm.minNormalExponent doubleFormat

/-- **Source:** §17.6, normal and subnormal binary64 output grids.
**Definition:** Compute the low-bit exponent of the selected binary64 grid.
**Rationale:** A tiny result uses a fixed step; a normal result uses the current binade's step.
**Formalization:** Use the same pre-rounding magnitude test as the Arm reference. -/
def roundingExponent (x : Rat) : Int :=
  if x.abs < binaryScale minimum then minimum - 52 else binaryExponent x - 52

private def packetValue (packet : StageOne) : Rat :=
  signed packet.negative (representative packet * binaryScale packet.exponent)

/-- **Source:** §§17.6–17.7, encoded output and status from the finite datapath.
**Definition:** Round and encode the prepared first-cycle packet with the Arm reference policy.
**Rationale:** Its representative carries all the information needed by the later rounding step.
**Formalization:** The caller supplies the zero sign and the incoming FPSCR bits. -/
def finishPacket (r : BitVec 32) (zeroSign : Bool) (packet : StageOne) : Option (Arm.Result doubleFormat) :=
  Arm.finish .double r zeroSign (packetValue packet)

private theorem signedFacts (negative : Bool) (x : Rat) (positive : 0 < x) :
    (signed negative x).abs = x ∧ signed negative x ≠ 0 ∧ decide (signed negative x < 0) = negative := by
  cases negative
  · change x.abs = x ∧ x ≠ 0 ∧ decide (x < 0) = false
    exact ⟨Rat.abs_of_nonneg (Rat.le_of_lt positive), Rat.ne_of_gt positive,
      decide_eq_false (Rat.not_lt.mpr (Rat.le_of_lt positive))⟩
  · change (-x).abs = x ∧ -x ≠ 0 ∧ decide (-x < 0) = true
    rw [Rat.abs_neg, Rat.abs_of_nonneg (Rat.le_of_lt positive)]
    exact ⟨rfl, by grind, decide_eq_true (by grind)⟩

private theorem signedExponent (negative : Bool) (x : Rat) (positive : 0 < x) :
    binaryExponent (signed negative x) = binaryExponent x := by
  have h := signedFacts negative x positive
  simp only [binaryExponent, ite_eq_right h.2.1, ite_eq_right (Rat.ne_of_gt positive),
    h.1, Rat.abs_of_nonneg (Rat.le_of_lt positive)]

private theorem insideExponent (m : Nat) (mnz : m ≠ 0) (x : Rat) (e : Int)
    (lo : (m : Rat) < x) (hi : x < (m : Rat) + 1) :
    binaryExponent (x * binaryScale e) = (m.log2 : Int) + e := by
  have natScale (n : Nat) : binaryScale (n : Int) = ((2^n : Nat) : Rat) := by
    simp [binaryScale, Rat.zpow_natCast]
  have below : 2^m.log2 ≤ m := (Nat.le_log2 mnz).mp (Nat.le_refl _)
  have upper : m + 1 ≤ 2^(m.log2+1) := by
    have := (Nat.log2_lt mnz).mp (by omega : m.log2 < m.log2+1)
    omega
  have l := Rat.natCast_le_natCast.mpr below
  have u := Rat.natCast_le_natCast.mpr upper
  rw [Rat.natCast_add] at u
  have pos := binaryScale_pos e
  apply exponent_of_interval (Rat.mul_pos (Std.lt_of_le_of_lt Rat.natCast_nonneg lo) pos)
  · rw [binaryScale_add, natScale]
    exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt pos)
  · rw [show (m.log2 : Int) + e + 1 = (↑(m.log2 + 1) : Int) + e by omega,
      binaryScale_add, natScale]
    exact Rat.mul_lt_mul_of_pos_right (by grind) pos

private theorem tiny_iff (y : Rat) (nz : y ≠ 0) (e : Int) :
    y.abs < binaryScale e ↔ binaryExponent y < e := by
  obtain ⟨lo, hi⟩ := binaryExponent_bounds y nz
  constructor
  · intro h
    apply Decidable.byContradiction
    intro he
    have := binaryScale_le e (binaryExponent y) (by omega)
    grind
  · intro he
    have := binaryScale_le (binaryExponent y+1) e (by omega)
    grind

private theorem exactPacket (packet : StageOne) (exact : Rat)
    (rep : packet.Represents exact) (hs : packet.sticky = false) :
    packetValue packet = signed packet.negative exact := by
  obtain ⟨_, _, eq⟩ := rep
  have index := eq.mp hs
  change exact / binaryScale packet.exponent = (packet.coefficient.toNat : Rat) at index
  unfold packetValue representative
  rw [hs]
  simp only [Bool.false_eq_true, ite_false, Rat.add_zero]
  rw [← index, Rat.div_mul_cancel (Rat.ne_of_gt (binaryScale_pos _))]

/-- **Source:** Russinoff §§17.3 and 17.6, agreement of rounding for a sticky unit.
**Statement:** Two signed values strictly inside a binary unit interval have equal
binary64 data and status when the final rounding grid is coarser.
**Proof:** The open interval fixes tininess, and fixes the binade when normal.
Both values lie on the same side of each retained-index and midpoint cut.
**Formalization:** The interval index is an arbitrary natural number, including zero
when the unit is at most the minimum normal. -/
theorem finishOpenUnit_correct (r : BitVec 32) (z neg : Bool) (m : Nat) (e : Int) (v u : Rat)
    (vlo : (m : Rat) < v) (vhi : v < (m : Rat)+1)
    (ulo : (m : Rat) < u) (uhi : u < (m : Rat)+1)
    (minimumUnit : m = 0 → e ≤ minimum)
    (hlt : e < roundingExponent (signed neg (u*binaryScale e))) :
    Arm.finish .double r z (signed neg (v*binaryScale e)) =
      Arm.finish .double r z (signed neg (u*binaryScale e)) := by
  let unit := binaryScale e
  let a := signed neg (v*unit)
  let b := signed neg (u*unit)
  have vpos : 0 < v * unit := Rat.mul_pos (Std.lt_of_le_of_lt Rat.natCast_nonneg vlo) (binaryScale_pos _)
  have upos : 0 < u * unit := Rat.mul_pos (Std.lt_of_le_of_lt Rat.natCast_nonneg ulo) (binaryScale_pos _)
  obtain ⟨_, anz, asg⟩ := signedFacts neg (v*unit) vpos
  obtain ⟨_, bnz, bsg⟩ := signedFacts neg (u*unit) upos
  change a ≠ 0 at anz
  change decide (a < 0) = neg at asg
  change b ≠ 0 at bnz
  change decide (b < 0) = neg at bsg
  have regimes :
      (a.abs < binaryScale minimum ∧ b.abs < binaryScale minimum) ∨
      binaryExponent a = binaryExponent b := by
    by_cases h : m=0
    · left
      have hi (x : Rat) (xp : 0 < x*unit) (lt : x < (m : Rat)+1) :
          (signed neg (x*unit)).abs < binaryScale minimum := by
        rw [(signedFacts neg _ xp).1]
        rw [h] at lt
        have hx : x < 1 := by simpa only [Rat.natCast_ofNat,Rat.zero_add] using lt
        have le : binaryScale e ≤ binaryScale minimum := binaryScale_le _ _ (minimumUnit h)
        exact Std.lt_of_lt_of_le (by
          have p := Rat.mul_lt_mul_of_pos_right hx (binaryScale_pos e)
          rwa [Rat.one_mul] at p) le
      exact ⟨hi v vpos vhi, hi u upos uhi⟩
    · right
      have aexp : binaryExponent a = (m.log2 : Int)+e := by
        change binaryExponent (signed neg (v*unit)) = _
        rw [signedExponent _ _ vpos, insideExponent m h v _ vlo vhi]
      have bexp : binaryExponent b = (m.log2 : Int)+e := by
        change binaryExponent (signed neg (u*unit)) = _
        rw [signedExponent _ _ upos, insideExponent m h u _ ulo uhi]
      exact aexp.trans bexp.symm
  have tiny : a.abs < binaryScale minimum ↔ b.abs < binaryScale minimum := by
    obtain ⟨la,lb⟩ | eq := regimes
    · exact ⟨fun _ => lb, fun _ => la⟩
    · rw [tiny_iff a anz, tiny_iff b bnz, eq]
  change e < roundingExponent b at hlt
  let k := (roundingExponent b - e - 1).toNat
  have grid : binaryScale (roundingExponent b) = unit * ((2^k * 2 : Nat) : Rat) := by
    have sum : roundingExponent b = e + (↑(k+1) : Int) := by unfold k; omega
    have natScale (n : Nat) : binaryScale (n : Int) = ((2^n : Nat) : Rat) := by
      simp [binaryScale, Rat.zpow_natCast]
    rw [sum, binaryScale_add, natScale, Nat.pow_succ]
  have roundEq : roundGrid (Arm.roundingMode r) (binaryScale (roundingExponent b)) a =
      roundGrid (Arm.roundingMode r) (binaryScale (roundingExponent b)) b := by
    rw [grid]
    exact roundGrid_openUnit (Arm.roundingMode r) neg unit v u m k
      (binaryScale_pos _) vlo vhi ulo uhi
  change Arm.finish .double r z a = Arm.finish .double r z b
  by_cases bt : b.abs < binaryScale minimum
  · have atiny := tiny.mpr bt
    rw [roundingExponent, ite_eq_left bt] at roundEq
    have rd : roundDenormal (Arm.roundingMode r) doubleFormat.precision minimum a =
        roundDenormal (Arm.roundingMode r) doubleFormat.precision minimum b := by
      change roundDenormal (Arm.roundingMode r) 53 minimum a =
        roundDenormal (Arm.roundingMode r) 53 minimum b
      unfold roundDenormal
      rw [show minimum + 1 - 53 = minimum - 52 by omega]
      exact roundEq
    simp only [Arm.finish, Arm.Precision.format, ite_eq_right anz, ite_eq_right bnz, asg, bsg,
      atiny, bt, ite_true]
    rw [rd]
  · have et : binaryExponent a = binaryExponent b := regimes.resolve_left (fun h => bt h.2)
    have ant : ¬ a.abs < binaryScale minimum := fun h => bt (tiny.mp h)
    rw [roundingExponent, ite_eq_right bt] at roundEq
    have rd : roundPrecision (Arm.roundingMode r) doubleFormat.precision a =
        roundPrecision (Arm.roundingMode r) doubleFormat.precision b := by
      change roundPrecision (Arm.roundingMode r) 53 a = roundPrecision (Arm.roundingMode r) 53 b
      unfold roundPrecision
      rw [et, show binaryExponent b + 1 - 53 = binaryExponent b - 52 by omega]
      exact roundEq
    simp only [Arm.finish, Arm.Precision.format, ite_eq_right anz, ite_eq_right bnz, asg, bsg,
      ite_eq_right ant, ite_eq_right bt]
    rw [rd]

/-- **Source:** §§17.6–17.7, post-computation rounding and status.
**Statement:** An admissible bounded packet and the exact signed sum produce the same binary64 encoding and FPSCR flags.
**Proof:** For sticky packets, the common open unit fixes the sign, binade, and rounding result, including inexactness.
**Formalization:** The condition on the selected grid applies only to packets carrying discarded bits. -/
theorem finishPacket_correct (r : BitVec 32) (zeroSign : Bool) (packet : StageOne) (exact : Rat)
    (rep : packet.Represents exact)
    (retained : packet.sticky = true → packet.coefficient ≠ 0)
    (coarse : packet.sticky = true → packet.exponent < roundingExponent (signed packet.negative exact)) :
    finishPacket r zeroSign packet = Arm.finish .double r zeroSign (signed packet.negative exact) := by
  unfold finishPacket
  cases sticky : packet.sticky
  · rw [exactPacket packet exact rep sticky]
  let unit := binaryScale packet.exponent
  let m := packet.coefficient.toNat
  let u := exact / unit
  let v := representative packet
  have he : u*unit = exact := Rat.div_mul_cancel (Rat.ne_of_gt (binaryScale_pos _))
  obtain ⟨lower, upper, eq⟩ := rep
  change (m : Rat) ≤ u at lower
  change u < (m : Rat)+1 at upper
  change packet.sticky = false ↔ u = (m : Rat) at eq
  have strict : (m : Rat) < u := by
    have ne : u ≠ (m : Rat) := by
      intro h
      have := eq.mpr h
      rw [sticky] at this
      contradiction
    grind
  have vlo : (m : Rat) < v := by simp [v, representative, sticky, m]; grind
  have vhi : v < (m : Rat)+1 := by simp [v, representative, sticky, m]; grind
  change Arm.finish .double r zeroSign (signed packet.negative (v*unit)) = _
  rw [← he]
  apply finishOpenUnit_correct r zeroSign packet.negative m packet.exponent v u vlo vhi strict upper
  · intro empty
    exact False.elim (retained sticky (BitVec.eq_of_toNat_eq empty))
  · rw [he]
    exact coarse sticky

/-- **Source:** Chapter 17 introduction, two-cycle timing, and §17.7.
**Definition:** The clock-zero state has no output, the first clock exposes the word packet, and the second clock exposes encoded data and status.
**Rationale:** The interface permits an invariant at the arithmetic stage boundary.
**Formalization:** The wrapper holds the final observation after completion. -/
def encodedObservation (r : BitVec 32) (zeroSign : Bool) (p : Inputs) :
    Nat → Option (StageOne ⊕ Option (Arm.Result doubleFormat))
  | 0 => none
  | 1 => some (.inl (firstCycle p))
  | _+2 => some (.inr (finishPacket r zeroSign (firstCycle p)))

/-- **Source:** §§17.2–17.7, prepared finite arithmetic and result/status agreement.
**Statement:** The second and later cycle observations give the Arm reference encoding of the exact signed prepared sum.
**Proof:** Apply the first-cycle packet invariant and the final rounding/encoding theorem.
**Formalization:** The same proof covers exact near cancellation and inexact far alignment under the stated grid assumptions. -/
theorem encodedObservation_correct (r : BitVec 32) (zeroSign : Bool) (p : Inputs) (extra : Nat)
    (ordered : 0 ≤ magnitude p)
    (retained : (firstCycle p).sticky = true → (firstCycle p).coefficient ≠ 0)
    (coarse : (firstCycle p).sticky = true →
      (firstCycle p).exponent < roundingExponent (signed p.negative (exactMagnitude p))) :
    encodedObservation r zeroSign p (extra+2) = some (.inr
      (Arm.finish .double r zeroSign (signed p.negative (exactMagnitude p)))) := by
  obtain ⟨rep, sign⟩ := firstCycle_correct p ordered
  have co : (firstCycle p).sticky = true → (firstCycle p).exponent <
      roundingExponent (signed (firstCycle p).negative (exactMagnitude p)) := by rw [sign]; exact coarse
  change some (Sum.inr (α := StageOne) (finishPacket r zeroSign (firstCycle p))) = _
  rw [finishPacket_correct r zeroSign _ _ rep retained co, sign]

private def signedIndex (negative : Bool) (m : Nat) : Int :=
  if negative then -(m : Int) else m

private theorem signedIndex_value (negative : Bool) (m : Nat) (e : Int) :
    (⟨signedIndex negative m, e⟩ : Dyadic).value = signed negative ((m : Rat) * binaryScale e) := by
  cases negative <;> simp [Dyadic.value, signedIndex, signed, Rat.neg_mul, Rat.intCast_natCast]

/-- **Source:** §§17.1–17.2, large and small signed operands before alignment.
**Definition:** Reconstruct the two exact dyadic operands supplied to the word datapath.
**Rationale:** The lower operand's bit weight is the larger operand's weight divided by the alignment power of two.
**Formalization:** Reverse the lower operand's sign when the packet requests subtraction. -/
def referenceOperands (p : Inputs) : Dyadic × Dyadic :=
  let e := unitExponent p.exponent
  (⟨signedIndex p.negative (padded p.large).toNat, e⟩,
   ⟨signedIndex (p.negative ^^ p.subtract) (padded p.small).toNat, e - (p.distance : Int)⟩)

/-- **Source:** §§17.2–17.3, the prepared datapath and exact alignment model.
**Statement:** The signed prepared sum is the exact `alignAdd` result for the same inputs.
**Proof:** Transfer the smaller operand's exponent difference into its coefficient, then expand the sign cases.
**Formalization:** The existing exact alignment model uses the finer grid and the bounded model uses the larger operand's grid. -/
theorem represents_alignAdd (p : Inputs) :
    (alignAdd (referenceOperands p).1 (referenceOperands p).2).value =
      signed p.negative (exactMagnitude p) := by
  let a : Rat := ((padded p.large).toNat : Rat)
  let b : Rat := ((padded p.small).toNat : Rat)
  let e := unitExponent p.exponent
  let divisor : Rat := ((2^p.distance : Nat) : Rat)
  have ds : (binaryScale (p.distance : Int)) = divisor := by
    simp [divisor, binaryScale, Rat.zpow_natCast]
  have dp : 0 < divisor := ds ▸ binaryScale_pos (p.distance : Int)
  have eq : binaryScale (e - p.distance) * divisor = binaryScale e := by
    rw [← ds, ← binaryScale_add, show e - (p.distance : Int) + p.distance = e by omega]
  have small : b * binaryScale (e - p.distance) = (b / divisor) * binaryScale e := by
    rw [← eq]
    simp only [Rat.div_def]
    grind [Rat.inv_mul_cancel divisor (Rat.ne_of_gt dp)]
  rw [alignAdd_correct]
  change (⟨signedIndex p.negative (padded p.large).toNat, e⟩ : Dyadic).value +
    (⟨signedIndex (p.negative ^^ p.subtract) (padded p.small).toNat, e - p.distance⟩ : Dyadic).value = _
  rw [signedIndex_value, signedIndex_value]
  change signed p.negative (a * binaryScale e) + signed (p.negative ^^ p.subtract)
    (b * binaryScale (e - p.distance)) = signed p.negative
      ((if p.subtract then a - b/divisor else a + b/divisor) * binaryScale e)
  rw [small]
  cases p.negative <;> cases p.subtract <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      signed, Bool.false_eq_true, ite_false, ite_true] <;> grind

/-- **Source:** §§17.2–17.7, agreement with exact alignment and Arm rounding/status.
**Statement:** The staged encoding agrees with full alignment followed by one Arm rounding step.
**Proof:** Compose `encodedObservation_correct` with the representation of the original operands.
**Formalization:** This is the prepared numerical path with the caller's sign-of-zero and status policy. -/
theorem encodedObservation_refines (r : BitVec 32) (zeroSign : Bool) (p : Inputs) (extra : Nat)
    (ordered : 0 ≤ magnitude p)
    (retained : (firstCycle p).sticky = true → (firstCycle p).coefficient ≠ 0)
    (coarse : (firstCycle p).sticky = true →
      (firstCycle p).exponent < roundingExponent (signed p.negative (exactMagnitude p))) :
    encodedObservation r zeroSign p (extra+2) = some (.inr
      (Arm.finish .double r zeroSign (alignAdd (referenceOperands p).1 (referenceOperands p).2).value)) := by
  rw [represents_alignAdd]
  exact encodedObservation_correct r zeroSign p extra ordered retained coarse

/-- **Source:** §§17.2–17.7, normalization of the larger operand and finite output rounding.
**Statement:** Valid effective exponent distances and normalized high operands imply the bounded datapath's sticky-packet conditions.
**Proof:** Inexact far alignment leaves at least 106 significand bits before binary64 rounding, so its grid is strictly finer than either output grid.
**Formalization:** The first-cycle condition is needed only for exponents above the binade shared by exponent fields zero and one. -/
theorem encodedObservation_normalized (r : BitVec 32) (zeroSign : Bool) (p : Inputs) (extra : Nat)
    (ordered : 0 ≤ magnitude p) (distance : p.distance < max 1 p.exponent)
    (normal : 1 < p.exponent → 2^105 ≤ p.large.toNat) :
    encodedObservation r zeroSign p (extra+2) = some (.inr
      (Arm.finish .double r zeroSign (alignAdd (referenceOperands p).1 (referenceOperands p).2).value)) := by
  apply encodedObservation_refines r zeroSign p extra ordered
  · intro lost zero
    have h := (far_packet_bound p ordered distance normal lost).1
    rw [zero] at h
    change 2^105 ≤ 0 at h
    omega
  · intro lost
    let packet := firstCycle p
    let m := packet.coefficient.toNat
    let u := exactMagnitude p / binaryScale packet.exponent
    let y := signed p.negative (exactMagnitude p)
    have low := (far_packet_bound p ordered distance normal lost).1
    change 2^105 ≤ m at low
    have mnz : m ≠ 0 := by omega
    have lz : 105 ≤ m.log2 := (Nat.le_log2 mnz).mpr low
    obtain ⟨⟨lo, hi, eq⟩, _⟩ := firstCycle_correct p ordered
    change (m : Rat) ≤ u at lo
    change u < (m : Rat)+1 at hi
    have strict : (m : Rat) < u := by
      have ne : u ≠ (m : Rat) := by
        intro h
        have ff := eq.mpr h
        rw [lost] at ff
        contradiction
      grind
    have exactForm : u * binaryScale packet.exponent = exactMagnitude p :=
      Rat.div_mul_cancel (Rat.ne_of_gt (binaryScale_pos _))
    have up : 0 < u * binaryScale packet.exponent := Rat.mul_pos
      (Std.lt_of_le_of_lt Rat.natCast_nonneg strict) (binaryScale_pos _)
    have ynz := (signedFacts p.negative (u * binaryScale packet.exponent) up).2.1
    rw [exactForm] at ynz
    have ex : binaryExponent y = (m.log2 : Int) + packet.exponent := by
      change binaryExponent (signed p.negative (exactMagnitude p)) = _
      rw [← exactForm, signedExponent _ _ up, insideExponent m mnz u _ strict hi]
    change packet.exponent < roundingExponent y
    unfold roundingExponent
    split
    · next tiny =>
      have hx := (tiny_iff y ynz minimum).mp tiny
      omega
    · omega

/-!
For $1-2^{-110}$, the aligned packet stores $2^{106}-1$ and sticky is
set. Nearest-even rounds back to $1$ and sets the inexact status bit. The
proof below checks the encoded data and status at the second observation.
-/

/-- **Source:** §17.3, inexact far subtraction, and §17.6, nearest-even rounding.
**Statement:** A tiny subtraction from 1 records sticky and rounds to 1 with the inexact flag.
**Proof:** Evaluate the first- and second-cycle definitions.
**Formalization:** The two valid binary64 significands are both powers of two. -/
example :
    let p : Inputs := ⟨BitVec.ofNat 106 (2^105), BitVec.ofNat 106 (2^105), 110, 1023, true, false⟩
    (firstCycle p).coefficient.toNat = 2^106 - 1 ∧ (firstCycle p).sticky = true ∧
      encodedObservation 0 false p 2 = some (.inr (some ⟨0x3ff0000000000000, 16⟩)) := by
  decide +kernel

end FormalArithmetic.Datapath.NearFar64
