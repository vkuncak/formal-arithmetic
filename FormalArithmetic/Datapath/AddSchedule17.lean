import FormalArithmetic.Datapath.ScheduledAdd64

/-!
# Register boundaries of the binary64 adder

The timing question begins once the operands have been prepared. Take a
snapshot at each enabled edge to see which signals must survive a stall.
In the first cycle the alignment shifter and 108-bit adder run alongside
leading-zero anticipation. The normalizing shift produces the word at the
cycle boundary. The next cycle consumes the sign, adjusted exponent,
shifted coefficient, and rounding information. A special result has its
own data and status bundle and leaves the numerical enable clear.

Two exponent comparisons play different roles. The near-path selector
compares the raw exponent fields. The alignment shifter compares effective
fields, for which exponent zero has the same weight as exponent one.
A larger exponent field of two and a smaller field of zero therefore
select the far subtraction path and use a one-bit alignment distance.

Far subtraction doubles both operands before alignment. Lowering the
larger input exponent by one compensates for that extra shift. If
alignment discards bits, the physical packet describes a narrower
interval on the half-sized grid. The exact arithmetic and the final
rounding reference are the same.
-/

namespace FormalArithmetic.Datapath.AddSchedule17

open FormalArithmetic.Float FormalArithmetic.ISA
open FormalArithmetic.Datapath.NearFar64

/-- **Source:** Russinoff §§17.1–17.2 and the RAC functions `isFar` and `add`.
**Definition:** Magnitude-ordered significands and their raw biased exponent fields.
**Rationale:** Retaining both coded exponents makes the near-path choice
and the subnormal alignment rule independently observable.
**Formalization:** This port assumes exact prepared significands. The multiplier
tail and early-result classifier belong to the admission interface. -/
structure Prepared where
  large : BitVec 106
  small : BitVec 106
  largeExponent : BitVec 11
  smallExponent : BitVec 11
  subtract : Bool
  negative : Bool

/-- **Source:** Russinoff §17.2, exponent distance.
**Definition:** Interpret the raw exponent ports as inputs to the exact
prepared arithmetic specification.
**Rationale:** The first normal exponent field and the subnormal exponent
field have the same effective scale.
**Formalization:** The caller supplies magnitude-ordered ports. -/
def Prepared.arithmetic (p : Prepared) : Inputs :=
  ⟨p.large,p.small,max 1 p.largeExponent.toNat - max 1 p.smallExponent.toNat,
    p.largeExponent.toNat,p.subtract,p.negative⟩

/-- **Source:** Russinoff §17.2, Lemma 17.3.
**Definition:** Select near subtraction using the difference of the raw exponent fields.
**Rationale:** Only unlike signs with adjacent or equal fields can take the
near cancellation path.
**Formalization:** Compare the larger raw field with one above the smaller. -/
def Prepared.near (p : Prepared) : Bool :=
  p.subtract && decide (p.largeExponent.toNat ≤ p.smallExponent.toNat + 1)

private def doubleBeforeAlign (p : Prepared) : Bool := p.subtract && !p.near

private theorem near_distance (p : Prepared) (sel : p.near = true) :
    p.arithmetic.distance ≤ 1 := by
  have h : p.subtract = true ∧ p.largeExponent.toNat ≤ p.smallExponent.toNat+1 :=
    by simpa [Prepared.near] using sel
  dsimp [Prepared.arithmetic]
  omega

private theorem far_sub_field (p : Prepared) (sel : doubleBeforeAlign p = true) :
    2 ≤ p.largeExponent.toNat := by
  have h : p.subtract = true ∧ p.near = false := by simpa [doubleBeforeAlign] using sel
  have hn : ¬p.largeExponent.toNat ≤ p.smallExponent.toNat+1 :=
    by simpa [Prepared.near,h.1] using h.2
  omega

/-- **Source:** Russinoff §17.2, Lemma 17.6 and the `rshift` control in the RAC adder.
**Definition:** Compress the effective exponent distance to the seven-bit shifter control.
**Rationale:** Distances of at least 128 all exceed the word width, so the
high group sets bits six through four.
**Formalization:** Preserve the original four low bits in that group. -/
def alignmentShift (distance : Nat) : BitVec 7 :=
  BitVec.ofNat 7 (if distance < 128 then distance else 112+distance%16)

/-- **Source:** Russinoff §17.2, Lemma 17.6.
**Statement:** The seven-bit control produces the same aligned word and lost
tail bit as the full distance.
**Proof:** Below 128 the shifter receives the original distance. Above it the
two shifts both discard the entire 108-bit word.
**Formalization:** The equivalence covers arbitrary effective distances. -/
theorem alignmentShift_correct (distance : Nat) (word : BitVec 108) :
    shiftTail word (alignmentShift distance).toNat = shiftTail word distance := by
  unfold alignmentShift
  by_cases h : distance < 128
  · rw [ite_eq_left h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  · rw [ite_eq_right h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    unfold shiftTail
    rw [BitVec.ushiftRight_eq_zero (by omega : 108 ≤ 112+distance%16),
      BitVec.ushiftRight_eq_zero (by omega : 108 ≤ distance)]
    simp

private def bitWord (x : Bool) : BitVec 108 := if x then 1 else 0

private theorem subtractCarry (hi lo : BitVec 108) (lost : Bool) :
    hi + ~~~lo + bitWord (!lost) = hi - (lo + bitWord lost) := by
  cases lost <;> simp only [bitWord, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ite_true, ite_false, BitVec.not_eq_neg_add] <;> grind only

private theorem wordBool (x : Bool) : bitWord x = (BitVec.ofBool x).zeroExtend 108 := by
  cases x <;> decide

private def prepareWord (extra : Bool) (operand : BitVec 106) : BitVec 108 :=
  if extra then padded operand <<< 1 else padded operand

/-- **Source:** Russinoff §§17.2–17.3, `add`.
**Definition:** The physical alignment and adder signals before normalization.
**Rationale:** The low tail inhibits the subtraction carry-in when the
discarded fraction is nonzero.
**Formalization:** Carry-in is a single bit and the effective distance is
compressed before the 108-bit shifter. -/
structure AdderSignals where
  aligned : BitVec 108
  distance : BitVec 7
  carryIn : Bool
  sum : BitVec 108
  sticky : Bool

/-- **Source:** Russinoff §§17.2–17.3 and the RAC function `add`.
**Definition:** Execute the port's alignment, optional far pre-shift, and adder.
**Rationale:** Unlike signs use complement and carry-in to compute a difference.
**Formalization:** The wraparound behavior of the physical adder is explicit. -/
def adderSignals (p : Prepared) : AdderSignals :=
  let hi := prepareWord (doubleBeforeAlign p) p.large
  let lo := prepareWord (doubleBeforeAlign p) p.small
  let shift := alignmentShift p.arithmetic.distance
  let (aligned,lost) := shiftTail lo shift.toNat
  let carryIn := p.subtract && !lost
  let second := if p.subtract then ~~~aligned else aligned
  ⟨aligned,shift,carryIn,hi + second + bitWord carryIn,lost⟩

private theorem unscaled_add (p : Prepared) (same : doubleBeforeAlign p=false) :
    (adderSignals p).sum = (addAligned p.arithmetic).coefficient ∧
      (adderSignals p).sticky = (addAligned p.arithmetic).sticky ∧
      (adderSignals p).aligned = (shiftTail (padded p.small) p.arithmetic.distance).1 := by
  unfold adderSignals
  simp only [prepareWord,same,Bool.false_eq_true,ite_false]
  rw [alignmentShift_correct]
  unfold addAligned
  cases sub : p.subtract
  · simp [Prepared.arithmetic,sub,bitWord]
  · simp only [sub,Prepared.arithmetic,Bool.true_and, ite_true]
    rw [subtractCarry,wordBool]
    simp

/-- **Source:** Russinoff §17.6 and the RAC function `rndInfo`.
**Definition:** Increment and inexact controls for the ordinary retained cut
and for the one-bit-wider overflow cut.
**Rationale:** Both candidates are formed before the final exponent path
chooses a case.
**Formalization:** Select the same low, guard and sticky positions as the RAC masks. -/
structure RoundControls where
  incrementNormal : Bool
  incrementOverflow : Bool
  inexactNormal : Bool
  inexactOverflow : Bool

private def stickyBelow (sum : BitVec 108) (guard : Nat) : Bool :=
  decide (sum.toNat % 2^guard ≠ 0)

/-- **Source:** Russinoff §17.6, normal and overflow rounding positions.
**Definition:** Compute the two rounding candidates' control bits from the
shifted sum and the incoming sticky flag.
**Rationale:** The normal cut retains from bit 54; the overflow cut retains from bit 55.
**Formalization:** The two flag paths share the same signed rounding increment logic. -/
def roundControls (mode : RoundingMode) (negative : Bool) (sum : BitVec 108) (sticky : Bool) :
    RoundControls :=
  let guardN := sum.getLsbD 53
  let guardO := sum.getLsbD 54
  let sN := stickyBelow sum 53 || sticky
  let sO := stickyBelow sum 54 || sticky
  ⟨roundIncrement mode negative (sum.getLsbD 54) guardN sN,
    roundIncrement mode negative (sum.getLsbD 55) guardO sO,guardN || sN, guardO || sO⟩

/-- **Source:** Russinoff §§17.5–17.6, the first-cycle register boundary.
**Definition:** Capture the normalized 108-bit sum with the biased exponent,
sign, sticky, and rounding controls.
**Rationale:** The numerical second cycle can form both rounded prefixes
without referring to the operands.
**Formalization:** The observed right and left shifter controls have seven
bits each and the adjusted exponent has twelve bits. -/
structure NumericalRegisters where
  sumShft : BitVec 108
  expShft : BitVec 12
  rightShift : BitVec 7
  leftShift : BitVec 7
  negative : Bool
  sticky : Bool
  near : Bool
  rounding : RoundControls

/-- **Source:** Russinoff §§17.2–17.6, first-cycle data preparation.
**Definition:** Capture the numerical stage after shifting the unrounded sum.
**Rationale:** The near path uses the capped LZA shift, and far subtraction
decrements the stored exponent field to account for the extra operand shift.
**Formalization:** Both exponent and alignment controls are represented as words. -/
def captureNumerical (mode : RoundingMode) (p : Prepared) : NumericalRegisters :=
  let a := adderSignals p
  let exp := p.largeExponent.toNat
  let n := if p.near && decide (a.sum ≠ 0) then
    let aligned := normalizeNear64 (padded p.large) a.aligned exp
    (aligned.significand,aligned.shift,aligned.exponent)
  else (a.sum,0,if doubleBeforeAlign p then exp-1 else exp)
  ⟨n.1,BitVec.ofNat 12 n.2.2,a.distance,BitVec.ofNat 7 n.2.1,p.negative,
    a.sticky,p.near,roundControls mode p.negative n.1 a.sticky⟩

/-- **Source:** Russinoff §§17.5–17.6, interpretation of the adjusted exponent.
**Definition:** Decode the physical first-edge registers into the proved
arithmetic packet.
**Rationale:** Exponent fields zero and one use the same binary64 grid.
**Formalization:** The coefficient remains the shifted 108-bit word. -/
def NumericalRegisters.packet (r : NumericalRegisters) : StageOne :=
  ⟨r.sumShft,NearFar64.unitExponent r.expShft.toNat,r.sticky,r.negative⟩

/-- **Source:** Russinoff §17.6, the two retained prefixes from the `rounder` path.
**Definition:** Form the 54-bit normal and overflow rounding candidates.
**Rationale:** Their increments were determined in the first cycle.
**Formalization:** The shifted sum supplies bits 107 through 54 for the normal
candidate and bits 107 through 55 for the overflow candidate. -/
def roundedPrefixes (r : NumericalRegisters) : BitVec 54 × BitVec 54 :=
  (r.sumShft.extractLsb' 54 54 + (if r.rounding.incrementNormal then 1 else 0),
    (r.sumShft.extractLsb' 55 53).zeroExtend 54 + (if r.rounding.incrementOverflow then 1 else 0))


private theorem packet_unscaled (mode : RoundingMode) (p : Prepared)
    (same : doubleBeforeAlign p = false) :
    (captureNumerical mode p).packet = firstCycle p.arithmetic := by
  obtain ⟨sum,stk,alignment⟩ := unscaled_add p same
  have nearEq : p.near = (p.arithmetic.subtract && decide (p.arithmetic.distance ≤ 1)) := by
    cases hs : p.subtract
    · simp [Prepared.near,Prepared.arithmetic,hs]
    · have sel : p.near = true := by simpa [doubleBeforeAlign,hs] using same
      have nd := near_distance p sel
      have hp : p.arithmetic.subtract = true := hs
      simp [sel,hp,nd]
  have bound : p.largeExponent.toNat < 2^12 := by
    have := p.largeExponent.isLt
    omega
  change (captureNumerical mode p).packet = _
  simp only [captureNumerical,NumericalRegisters.packet]
  rw [sum,stk,alignment,nearEq]
  dsimp only [firstCycle]
  have raw : p.arithmetic.exponent = p.largeExponent.toNat := rfl
  rw [raw]
  split
  · simp only [BitVec.toNat_ofNat]
    have nBound : (normalizeNear64 (padded p.large)
        (shiftTail (padded p.small) p.arithmetic.distance).1 p.largeExponent.toNat).exponent < 2^12 := by
      dsimp only [normalizeNear64]
      omega
    rw [Nat.mod_eq_of_lt nBound]
    have one : (p.arithmetic.subtract && decide (p.arithmetic.distance ≤ 1)) = true := by
      rename_i enabled
      exact (Bool.and_eq_true_iff.mp enabled).1
    have near := near_distance p (by rw [nearEq,one])
    have lost : (addAligned p.arithmetic).sticky = false := by
      change (shiftTail (padded p.small) p.arithmetic.distance).2 = false
      rw [(shiftTail_correct _ _).2]
      have parity : (padded p.small).toNat % 2 = 0 := by
        simp only [padded,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.reducePow]
        omega
      have rem : (padded p.small).toNat % 2^p.arithmetic.distance = 0 := by
        obtain hd | hd : p.arithmetic.distance=0 ∨ p.arithmetic.distance=1 := by omega
        · rw [hd,Nat.pow_zero,Nat.mod_one]
        · rw [hd,Nat.pow_one]
          exact parity
      simp [rem]
    rw [lost]
    rfl
  · simp only [same,Bool.false_eq_true,ite_false,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    rfl

private theorem shiftedPadded (x : BitVec 106) :
    (padded x <<< 1).toNat = 2*(padded x).toNat := by
  have bound := x.isLt
  have base : (padded x).toNat = 2*x.toNat := by
    simp only [padded,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,Nat.shiftLeft_eq,Nat.reducePow]
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.reducePow,base]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem scaledDiv (n d : Nat) (positive : 0 < d) :
    (n : Rat)/(d : Rat) = ((n/d : Nat) : Rat)+(n%d : Nat)/(d : Rat) := by
  have cast := congrArg (fun x : Nat => (x : Rat)/(d : Rat)) (Nat.div_add_mod n d)
  have nonzero : (d : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr positive)
  simp only [Rat.natCast_add,Rat.natCast_mul] at cast
  simp only [Rat.div_def,Rat.add_mul] at cast ⊢
  rw [Rat.mul_comm (d : Rat) ((n/d : Nat) : Rat),Rat.mul_assoc,Rat.mul_inv_cancel _ nonzero,
    Rat.mul_one] at cast
  exact cast.symm

private theorem subInterval (hi lo : BitVec 108) (distance : Nat)
    (order : 0 ≤ (hi.toNat : Rat)-(lo.toNat : Rat)/((2^distance : Nat) : Rat)) :
    let shifted := shiftTail lo distance
    let result := hi - (shifted.1 + bitWord shifted.2)
    let expected := (hi.toNat : Rat)-(lo.toNat : Rat)/((2^distance : Nat) : Rat)
    (result.toNat : Rat) ≤ expected ∧ expected < (result.toNat : Rat)+1 ∧
      (shifted.2=false ↔ expected = (result.toNat : Rat)) := by
  let denom := 2^distance
  let q := (shiftTail lo distance).1
  let lost := (shiftTail lo distance).2
  let t := (lo.toNat % denom : Nat) / (denom : Rat)
  have dp : 0 < denom := Nat.two_pow_pos _
  have rPos : 0 < (denom : Rat) := Rat.natCast_pos.mpr dp
  have parts := shiftTail_correct lo distance
  have Q : q.toNat = lo.toNat / denom := parts.1
  have loss : lost = decide (lo.toNat % denom ≠ 0) := parts.2
  have disect : (lo.toNat : Rat)/(denom : Rat) = (q.toNat : Rat)+t := by
    rw [Q]
    exact scaledDiv _ _ dp
  have t0 : 0 ≤ t := by
    unfold t
    rw [Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr rPos))
  have t1 : t < 1 := by
    unfold t
    rw [Rat.div_lt_iff rPos,Rat.one_mul,Rat.natCast_lt_natCast]
    exact Nat.mod_lt _ dp
  have tz : lost=false ↔ t=0 := by
    rw [loss]
    have eq : t=0 ↔ lo.toNat % denom=0 := by
      constructor
      · intro h
        have e := congrArg (fun r : Rat => r*(denom : Rat)) h
        rwa [Rat.div_mul_cancel (Rat.ne_of_gt rPos),Rat.zero_mul,Rat.natCast_eq_zero_iff] at e
      · intro h
        simp [t,h,Rat.div_def]
    simp [eq]
  let expected := (hi.toNat : Rat)-(lo.toNat : Rat)/(denom : Rat)
  let result := hi-(q+bitWord lost)
  have caseEq : expected = (hi.toNat : Rat)-(q.toNat : Rat)-t := by
    unfold expected
    rw [disect]
    grind only
  have above : 0 ≤ expected := order
  have fits : q.toNat+lost.toNat ≤ hi.toNat := by
    cases L : lost
    · have h : (q.toNat : Rat) ≤ (hi.toNat : Rat) := by grind only
      simp [Rat.natCast_le_natCast.mp h]
    · have strict : (q.toNat : Rat) < (hi.toNat : Rat) := by
        have notZero : t ≠ 0 := fun h => by have e := tz.mpr h; rw [L] at e; contradiction
        grind only
      have h := Rat.natCast_lt_natCast.mp strict
      simp only [Bool.toNat_true]
      omega
  have acc : (q+bitWord lost).toNat = q.toNat+lost.toNat := by
    have hbit : (bitWord lost).toNat = lost.toNat := by cases lost <;> decide
    rw [BitVec.toNat_add,hbit,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fits hi.isLt)]
  have dec : (result.toNat : Rat) = (hi.toNat : Rat)-(q.toNat : Rat)-(lost.toNat : Rat) := by
    unfold result
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [acc]; exact fits)),acc]
    have e := congrArg (fun x : Nat => (x : Rat)) (Nat.sub_add_cancel fits)
    rw [Rat.natCast_add,Rat.natCast_add] at e
    grind only
  change (result.toNat : Rat) ≤ expected ∧ expected < (result.toNat : Rat)+1 ∧ _
  rw [dec,caseEq]
  cases L : lost
  · have h := tz.mp L
    simp only [Bool.toNat_false,Rat.natCast_ofNat,h]
    grind only
  · have h : 0 < t := by
      have no : t ≠ 0 := fun hh => by have bad := tz.mpr hh; rw [L] at bad; contradiction
      grind only
    simp only [Bool.toNat_true,Rat.natCast_ofNat]
    grind only

private theorem farScaled (mode : RoundingMode) (p : Prepared)
    (sel : doubleBeforeAlign p = true) :
    let packet := (captureNumerical mode p).packet
    packet.exponent = NearFar64.unitExponent p.arithmetic.exponent - 1 ∧
      packet.coefficient = (adderSignals p).sum ∧ packet.sticky=(adderSignals p).sticky := by
  have controls : p.subtract = true ∧ p.near = false := by simpa [doubleBeforeAlign] using sel
  have lower := far_sub_field p sel
  have upper := p.largeExponent.isLt
  have field : (BitVec.ofNat 12 (p.largeExponent.toNat-1)).toNat =
      p.largeExponent.toNat-1 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  simp only [captureNumerical,NumericalRegisters.packet, controls.2,Bool.false_and,
    Bool.false_eq_true,ite_false,sel,ite_true,field]
  change NearFar64.unitExponent (p.largeExponent.toNat-1) = NearFar64.unitExponent p.largeExponent.toNat - 1 ∧ _
  refine ⟨?_,trivial,trivial⟩
  unfold NearFar64.unitExponent
  have a : max 1 (p.largeExponent.toNat : Int) = p.largeExponent.toNat := Int.max_eq_right (by omega)
  have b : max 1 ((p.largeExponent.toNat-1 : Nat) : Int) = ((p.largeExponent.toNat-1 : Nat) : Int) :=
    Int.max_eq_right (by omega)
  rw [a,b]
  omega

/-- **Source:** Russinoff §§17.2–17.5, Lemmas 17.9 and 17.13.
**Statement:** The physical first-edge coefficient and sticky flag describe the
exact prepared magnitude on the exponent field's grid.
**Proof:** Use the first-cycle invariant for the unscaled paths. Far subtraction
doubles both coefficients and uses a half-size unit, with a carry-in repair
when the alignment drops a nonzero tail.
**Formalization:** An unsigned interval permits the additional retained bit of
the far subtraction packet. The original simpler packet may have coarser bounds. -/
theorem captureNumerical_represents (mode : RoundingMode) (p : Prepared)
    (ordered : 0 ≤ magnitude p.arithmetic) :
    ((captureNumerical mode p).packet).Represents (exactMagnitude p.arithmetic) := by
  by_cases h : doubleBeforeAlign p = true
  · have controls : p.subtract = true ∧ p.near = false := by simpa [doubleBeforeAlign] using h
    let a := padded p.large <<< 1
    let b := padded p.small <<< 1
    let q := shiftTail b p.arithmetic.distance
    let v := a - (q.1 + bitWord q.2)
    let d : Rat := ((2^p.arithmetic.distance : Nat) : Rat)
    have expected : (a.toNat : Rat)-(b.toNat : Rat)/d = 2*magnitude p.arithmetic := by
      simp only [a,b,shiftedPadded,Rat.natCast_mul,Rat.natCast_ofNat,magnitude]
      have sub : p.arithmetic.subtract = true := controls.1
      rw [ite_eq_left sub]
      change 2*(padded p.large).toNat-2*(padded p.small).toNat/d =
        2*((padded p.large).toNat-(padded p.small).toNat/d)
      simp only [Rat.div_def]
      grind only
    have bounds := subInterval a b p.arithmetic.distance (by rw [expected]; grind only)
    have result : (adderSignals p).sum = v ∧ (adderSignals p).sticky = q.2 := by
      unfold adderSignals
      simp only [prepareWord,h,controls.1,Bool.true_and,ite_true]
      rw [alignmentShift_correct,subtractCarry]
      exact ⟨rfl,rfl⟩
    have physical := farScaled mode p h
    have scale : binaryScale (NearFar64.unitExponent p.arithmetic.exponent) =
        2*binaryScale (NearFar64.unitExponent p.arithmetic.exponent-1) := by
      conv => lhs; rw [show NearFar64.unitExponent p.arithmetic.exponent =
        1+(NearFar64.unitExponent p.arithmetic.exponent-1) by omega,binaryScale_add]
      rw [show binaryScale 1 = (2 : Rat) by decide +kernel]
    have units : exactMagnitude p.arithmetic / binaryScale ((captureNumerical mode p).packet.exponent) =
        2*magnitude p.arithmetic := by
      rw [physical.1,exactMagnitude]
      conv => lhs; lhs; rhs; rw [scale]
      rw [← Rat.mul_assoc,Rat.mul_div_cancel (Rat.ne_of_gt (binaryScale_pos _)),Rat.mul_comm]
    dsimp [StageOne.Represents]
    rw [units,physical.2.1,physical.2.2,result.1,result.2,← expected]
    exact bounds
  · have hn : doubleBeforeAlign p = false := by cases hh : doubleBeforeAlign p <;> simp_all
    rw [packet_unscaled mode p hn]
    exact (firstCycle_correct p.arithmetic ordered).1


private def bitBeforeShift (word : BitVec 108) (shift bit : Nat) : Bool :=
  !decide (bit < shift) && word.getLsbD (bit-shift)

private theorem bitBeforeShift_eq (word : BitVec 108) (shift bit : Nat) (live : bit<108) :
    bitBeforeShift word shift bit = (word <<< shift).getLsbD bit := by
  rw [BitVec.getLsbD_shiftLeft]
  simp only [bitBeforeShift,live,decide_true,Bool.true_and]

private theorem stickyBeforeShift (word : BitVec 108) (shift bit : Nat) (live : bit≤108) :
    stickyBelow word (bit-shift) = stickyBelow (word <<< shift) bit := by
  simp only [stickyBelow,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 live)]
  by_cases h : shift≤bit
  · have e : 2^bit = 2^(bit-shift)*2^shift := by
      rw [← Nat.pow_add,Nat.sub_add_cancel h]
    conv => rhs; rw [e,Nat.mul_mod_mul_right]
    have h : 2^shift ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos shift)
    simp only [ne_eq,Nat.mul_eq_zero,h,or_false]
  · have e : shift = (shift-bit)+bit := by omega
    rw [show bit-shift=0 by omega,Nat.pow_zero,Nat.mod_one]
    conv => rhs; rw [e,Nat.pow_add,← Nat.mul_assoc,Nat.mul_mod_left]

/-- **Source:** Russinoff §17.6 and the RAC function `rndInfo`.
**Definition:** Evaluate the rounding controls directly on the pre-shift word
with the positional masks shifted in the opposite direction.
**Rationale:** The two masks operate in parallel with normalization.
**Formalization:** The bit range below the shifted guard is a power-of-two remainder test. -/
def roundControlsBeforeShift (mode : RoundingMode) (negative : Bool) (sum : BitVec 108)
    (shift : Nat) (sticky : Bool) : RoundControls :=
  let guardN := bitBeforeShift sum shift 53
  let guardO := bitBeforeShift sum shift 54
  let sN := stickyBelow sum (53-shift) || sticky
  let sO := stickyBelow sum (54-shift) || sticky
  ⟨roundIncrement mode negative (bitBeforeShift sum shift 54) guardN sN,
    roundIncrement mode negative (bitBeforeShift sum shift 55) guardO sO,guardN || sN, guardO || sO⟩

/-- **Source:** Russinoff §17.6, Lemmas 17.15–17.16.
**Statement:** The pre-shift masks and the shifted word give exactly the same
increments and inexact flags for both retained cuts.
**Proof:** Move each single-bit read and each low-bit mask across the shift.
**Formalization:** The proof covers shifts that move all relevant low bits out
of the normal or overflow rounding positions. -/
theorem roundControlsBeforeShift_correct (mode : RoundingMode) (negative : Bool)
    (sum : BitVec 108) (shift : Nat) (sticky : Bool) :
    roundControlsBeforeShift mode negative sum shift sticky =
      roundControls mode negative (sum <<< shift) sticky := by
  simp only [roundControlsBeforeShift,roundControls,bitBeforeShift_eq sum shift 53 (by decide),
    bitBeforeShift_eq sum shift 54 (by decide),bitBeforeShift_eq sum shift 55 (by decide),
    stickyBeforeShift sum shift 53 (by decide),stickyBeforeShift sum shift 54 (by decide)]


/-- **Source:** Chapter 17 introduction and §17.1, `checkSpecial`.
**Definition:** The classified request at the entrance to the two-cycle adder.
**Rationale:** A special instruction forwards its data and accumulated FPSCR
through a separate lane instead of enabling the numerical datapath.
**Formalization:** Special classification and operand admission are upstream
of this register model. -/
inductive Request where
  | numerical (inputs : Prepared) (status : BitVec 32) (zeroSign : Bool)
  | special (data : BitVec 64) (status : BitVec 32)

/-- **Source:** Chapter 17 introduction and §§17.5–17.6.
**Definition:** The mutually exclusive register bundles at the first enabled clock.
**Rationale:** Neither numerical exponent adjustment nor rounding is enabled
in the special lane.
**Formalization:** The status forwarded from admission is captured at the same edge as
the selected data path. -/
inductive FirstEdge where
  | numerical (words : NumericalRegisters) (status : BitVec 32) (zeroSign : Bool)
  | special (data : BitVec 64) (status : BitVec 32)

/-- **Source:** Chapter 17 introduction and §17.1, separate special and numerical logic.
**Definition:** The enable of the numerical rounding path.
**Rationale:** The first-edge tag determines whether the arithmetic registers
feed retirement.
**Formalization:** A special bundle enables only its bypass. -/
def FirstEdge.numericalEnable : FirstEdge → Bool
  | .numerical _ _ _ => true
  | .special _ _ => false

/-- **Source:** Chapter 17 introduction and §§17.5–17.7.
**Definition:** An issued input, the first-edge register bundle, or the retired result.
**Rationale:** Name the cycle boundary so numerical invariants can be stated on
the data actually available at that edge.
**Formalization:** The model uses a common two-edge retirement interface for both lanes. -/
inductive ClockState where
  | issued (input : Request)
  | first (registers : FirstEdge)
  | retired (result : Option (Arm.Result doubleFormat))

/-- **Source:** Chapter 17 introduction, the two-cycle computation.
**Definition:** Advance one enabled clock or hold the current registers.
**Rationale:** Capture the result of alignment and normalization first, then apply
the second-cycle output policy to that captured data.
**Formalization:** The numerical retirement uses the previously proved Arm
encoding of the decoded packet. -/
def clockStep (enable : Bool) (s : ClockState) : ClockState :=
  if enable then
    match s with
    | .issued (.numerical p status zeroSign) =>
      .first (.numerical (captureNumerical (Arm.roundingMode status) p) status zeroSign)
    | .issued (.special data status) => .first (.special data status)
    | .first (.numerical registers status zeroSign) =>
      .retired (finishPacket status zeroSign registers.packet)
    | .first (.special data status) => .retired (some ⟨data,status⟩)
    | .retired result => .retired result
  else s

/-- **Source:** Chapter 17 introduction, clocked data flow and the special bypass.
**Statement:** A special operand result keeps the numerical path disabled
and retires with the original forwarded words.
**Proof:** Evaluate the two clock steps.
**Formalization:** All 64 result bits and all 32 status bits are preserved. -/
theorem special_two_edges (data : BitVec 64) (status : BitVec 32) :
    (FirstEdge.special data status).numericalEnable = false ∧
    clockStep true (.issued (.special data status)) = .first (.special data status) ∧
    clockStep true (clockStep true (.issued (.special data status))) =
      .retired (some ⟨data,status⟩) :=
  ⟨rfl,rfl,rfl⟩

/-- **Source:** Chapter 17 introduction, two-cycle computation.
**Definition:** Observe the registers after the given number of clocks.
**Rationale:** A disabled clock leaves the data and stage tag unchanged.
**Formalization:** The enable schedule can insert any number of holds before
either edge. -/
def observe (input : Request) (enabled : Nat → Bool) : Nat → ClockState
  | 0 => .issued input
  | cycle+1 => clockStep (enabled cycle) (observe input enabled cycle)

private def numberOfEdges (enabled : Nat → Bool) : Nat → Nat
  | 0 => 0
  | cycle+1 => numberOfEdges enabled cycle+(enabled cycle).toNat

private def edgeState (input : Request) : Nat → ClockState
  | 0 => .issued input
  | edge+1 => clockStep true (edgeState input edge)

/-- **Source:** Chapter 17 introduction, register schedule.
**Statement:** A stalled computation observes the same register data as
a continuous run with the same number of enabled edges.
**Proof:** Induct over clocks and use the step's hold law when the enable is clear.
**Formalization:** The observation continues to hold the retired state after
the two active cycles have completed. -/
theorem observe_enabled_edges (input : Request) (enabled : Nat → Bool) (cycle : Nat) :
    observe input enabled cycle = edgeState input (numberOfEdges enabled cycle) := by
  induction cycle with
  | zero => rfl
  | succ c ih =>
    have h (edge : Nat) :
        clockStep (enabled c) (edgeState input edge) =
          edgeState input (edge+(enabled c).toNat) := by
      cases enabled c <;> rfl
    simp only [observe,numberOfEdges,ih,h]

/-- **Source:** Chapter 17 introduction and §§17.5–17.7.
**Statement:** Given the second-cycle grid admission, the two enabled edges of the
word-register model retire the exact rounded and encoded prepared sum.
**Proof:** Decode the captured packet and apply the shared rounding theorem.
**Formalization:** The physical packet's grid and the final format grid may differ. -/
theorem numerical_two_edges (p : Prepared) (status : BitVec 32) (z : Bool)
    (ordered : 0 ≤ magnitude p.arithmetic)
    (wideEnough : let v := (captureNumerical (Arm.roundingMode status) p).packet
      v.sticky = true → v.coefficient ≠ 0 ∧
        v.exponent < roundingExponent (signed p.negative (exactMagnitude p.arithmetic))) :
    clockStep true (clockStep true (.issued (.numerical p status z))) =
      .retired (Arm.finish .double status z (signed p.negative (exactMagnitude p.arithmetic))) := by
  let v := (captureNumerical (Arm.roundingMode status) p).packet
  have R : v.Represents (exactMagnitude p.arithmetic) :=
    captureNumerical_represents (Arm.roundingMode status) p ordered
  have N : v.negative = p.negative := rfl
  have cap : v.sticky=true → v.exponent < roundingExponent (signed v.negative (exactMagnitude p.arithmetic)) := by
    intro h
    rw [N]
    exact (wideEnough h).2
  change ClockState.retired (finishPacket status z v) = _
  rw [finishPacket_correct _ _ _ _ R (fun h => (wideEnough h).1) cap,N]


private theorem farSub_nonzeroPrefix (mode : RoundingMode) (p : Prepared)
    (sel : doubleBeforeAlign p=true) (ordered : 0 ≤ magnitude p.arithmetic)
    (normal : 1 < p.largeExponent.toNat → 2^105 ≤ p.large.toNat)
    (discarded : (captureNumerical mode p).packet.sticky=true) :
    2^106 ≤ (captureNumerical mode p).packet.coefficient.toNat := by
  let v := (captureNumerical mode p).packet
  let a := padded p.large <<< 1
  let b := padded p.small <<< 1
  let dist := p.arithmetic.distance
  let d : Rat := ((2^dist : Nat) : Rat)
  have B := farScaled mode p sel
  have H := far_sub_field p sel
  have sub : p.subtract=true := (show p.subtract = true ∧ p.near = false by
    simpa [doubleBeforeAlign] using sel).1
  have physicalSticky : (shiftTail b dist).2=true := by
    rw [B.2.2] at discarded
    simpa only [adderSignals,prepareWord,sel,ite_true,alignmentShift_correct] using discarded
  have dlarge : 2 ≤ dist := by
    apply Decidable.byContradiction
    intro low
    have bits := (shiftTail_correct b dist).2
    rw [physicalSticky] at bits
    have hz : b.toNat % 2^dist = 0 := by
      have either : dist=0 ∨ dist=1 := by omega
      rcases either with zero | one
      · rw [zero,Nat.pow_zero,Nat.mod_one]
      · rw [one,Nat.pow_one]
        unfold b
        rw [shiftedPadded]
        omega
    simp [hz] at bits
  have D : (4 : Rat) ≤ d := by
    exact Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right Nat.zero_lt_two dlarge)
  have Dpos : 0 < d := Rat.natCast_pos.mpr (Nat.two_pow_pos _)
  have large := normal (by omega)
  have A : 2^107 ≤ a.toNat := by
    unfold a
    rw [shiftedPadded]
    have pad : (padded p.large).toNat = 2*p.large.toNat := by
      have raw := p.large.isLt
      simp only [padded,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,Nat.shiftLeft_eq,Nat.reducePow]
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    rw [pad]
    omega
  have hi : (b.toNat : Rat)/d < ((2^106 : Nat) : Rat) := by
    apply (Rat.div_lt_iff Dpos).mpr
    have ba : (b.toNat : Rat) < ((2^108 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr b.isLt
    have dd := Rat.mul_le_mul_of_nonneg_left D (Rat.natCast_nonneg (a := 2^106))
    have same : ((2^106 : Nat) : Rat)*4 = ((2^108 : Nat) : Rat) := by decide +kernel
    rw [same] at dd
    exact Std.lt_of_lt_of_le ba dd
  have ah : ((2^107 : Nat) : Rat) ≤ a.toNat := Rat.natCast_le_natCast.mpr A
  have X : (a.toNat : Rat)-(b.toNat : Rat)/d = 2*magnitude p.arithmetic := by
    simp only [a,b,shiftedPadded,Rat.natCast_mul,Rat.natCast_ofNat,magnitude]
    rw [ite_eq_left (show p.arithmetic.subtract = true from sub)]
    change 2*(padded p.large).toNat-2*(padded p.small).toNat/d =
      2*((padded p.large).toNat-(padded p.small).toNat/d)
    simp only [Rat.div_def]
    grind only
  have units :
      exactMagnitude p.arithmetic / binaryScale v.exponent =
        (a.toNat : Rat)-(b.toNat : Rat)/d := by
    rw [X,B.1,exactMagnitude]
    have scale : binaryScale (NearFar64.unitExponent p.arithmetic.exponent) =
        2*binaryScale (NearFar64.unitExponent p.arithmetic.exponent-1) := by
      conv => lhs; rw [show NearFar64.unitExponent p.arithmetic.exponent =
        1+(NearFar64.unitExponent p.arithmetic.exponent-1) by omega,binaryScale_add]
      rw [show binaryScale 1 = (2 : Rat) by decide +kernel]
    conv => lhs; lhs; rhs; rw [scale]
    rw [← Rat.mul_assoc,Rat.mul_div_cancel (Rat.ne_of_gt (binaryScale_pos _)),Rat.mul_comm]
  have upper := (captureNumerical_represents mode p ordered).2.1
  change exactMagnitude p.arithmetic / binaryScale v.exponent <
    (v.coefficient.toNat : Rat)+1 at upper
  rw [units] at upper
  have c : ((2^106 : Nat) : Rat) < (v.coefficient.toNat : Rat)+1 := by
    have e : ((2^107 : Nat) : Rat)=2*((2^106 : Nat) : Rat) := by decide +kernel
    grind only
  have n : 2^106 < v.coefficient.toNat+1 := Rat.natCast_lt_natCast.mp
    (by simpa only [Rat.natCast_add,Rat.natCast_ofNat] using c)
  change 2^106 ≤ v.coefficient.toNat
  omega

/-- **Source:** Russinoff §§17.5–17.7, normalization and output rounding.
**Statement:** On prepared finite inputs with a normalized larger significand
above the first exponent binade, the two-edge datapath retires the exact
Arm result and status.
**Proof:** Use the existing packet proof outside far subtraction. On far
subtraction a discarded bit implies a sufficiently large alignment distance,
so the extra operand shift leaves a leading bit at or above position 106.
**Formalization:** The theorem covers denormal input exponent adjustment and
all incoming FPSCR rounding modes. -/
theorem numerical_two_edges_normalized (p : Prepared) (status : BitVec 32) (z : Bool)
    (ordered : 0 ≤ magnitude p.arithmetic)
    (normal : 1 < p.largeExponent.toNat → 2^105 ≤ p.large.toNat) :
    clockStep true (clockStep true (.issued (.numerical p status z))) =
      .retired (Arm.finish .double status z (signed p.negative (exactMagnitude p.arithmetic))) := by
  let mode := Arm.roundingMode status
  let v := (captureNumerical mode p).packet
  by_cases h : doubleBeforeAlign p=true
  · apply numerical_two_edges p status z ordered
    dsimp only
    intro sticky
    have coeff := farSub_nonzeroPrefix mode p h ordered normal sticky
    have nz : v.coefficient ≠ 0 := by
      intro bad
      change 2^106 ≤ v.coefficient.toNat at coeff
      rw [bad] at coeff
      change 2^106 ≤ 0 at coeff
      omega
    let y := signed p.negative (exactMagnitude p.arithmetic)
    let E := v.exponent
    let U := binaryScale E
    have repr := (captureNumerical_represents mode p ordered).1
    change (v.coefficient.toNat : Rat) ≤ exactMagnitude p.arithmetic / U at repr
    have ru := Rat.mul_le_mul_of_nonneg_right repr (Rat.le_of_lt (binaryScale_pos E))
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (binaryScale_pos E))] at ru
    have mag : ((2^106 : Nat) : Rat)*U ≤ exactMagnitude p.arithmetic :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr coeff)
        (Rat.le_of_lt (binaryScale_pos E))) ru
    have yPos : 0 < exactMagnitude p.arithmetic := Std.lt_of_lt_of_le
      (Rat.mul_pos (Rat.natCast_pos.mpr (Nat.two_pow_pos _)) (binaryScale_pos E)) mag
    have av : y.abs = exactMagnitude p.arithmetic := by
      unfold y signed
      split <;> simp [Rat.abs_of_nonneg (Rat.le_of_lt yPos)]
    have ynz : y ≠ 0 := by
      intro zero
      rw [zero, Rat.abs_zero] at av
      grind only
    have power : ((2^106 : Nat) : Rat)*U = binaryScale (E+106) := by
      unfold U
      rw [show ((2^106 : Nat) : Rat) = binaryScale 106 by decide +kernel,
        ← binaryScale_add,Int.add_comm]
    rw [power,← av] at mag
    refine ⟨nz,?_⟩
    change E < roundingExponent y
    unfold roundingExponent
    split
    · rename_i tiny
      have low : E+106 < Arm.minNormalExponent doubleFormat := by
        apply Decidable.byContradiction
        intro bad
        have e := binaryScale_le (Arm.minNormalExponent doubleFormat) (E+106) (by omega)
        grind only
      change E < Arm.minNormalExponent doubleFormat - 52
      omega
    · have bound : E+106 ≤ binaryExponent y := by
        apply Decidable.byContradiction
        intro high
        have ge := binaryScale_le (binaryExponent y+1) (E+106) (by omega)
        have lt := (binaryExponent_bounds y ynz).2
        grind only
      omega
  · have hn : doubleBeforeAlign p=false := by cases a : doubleBeforeAlign p <;> simp_all
    have dist : p.arithmetic.distance < max 1 p.arithmetic.exponent := by
      dsimp [Prepared.arithmetic]
      omega
    have h := encodedObservation_normalized status z p.arithmetic 0 ordered dist normal
    change some (Sum.inr (α := StageOne) (finishPacket status z (firstCycle p.arithmetic))) =
      some (.inr (Arm.finish .double status z
        (alignAdd (referenceOperands p.arithmetic).1 (referenceOperands p.arithmetic).2).value)) at h
    rw [represents_alignAdd] at h
    have eq := Sum.inr.inj (Option.some.inj h)
    change ClockState.retired (finishPacket status z v) = _
    rw [show v = firstCycle p.arithmetic from packet_unscaled mode p hn,eq]
    rfl

/-!
Consider $1-2^{-110}$. The exponent distance is 110 and the first
clock takes the far subtraction path. The shifted sum is $2^{107}-1$
on the finer grid and sticky is set. The adjusted biased exponent is
1022. Nearest even returns exactly one and raises the inexact flag.

```lean
import FormalArithmetic.Datapath.AddSchedule17
open FormalArithmetic.Datapath.AddSchedule17

def inputs : Prepared :=
  ⟨BitVec.ofNat 106 (2^105), BitVec.ofNat 106 (2^105), 1023, 913, true, false⟩

#eval let r := captureNumerical .nearestEven inputs
  (r.expShft.toNat, r.rightShift.toNat, r.sumShft.toNat, r.sticky)
```
-/

end FormalArithmetic.Datapath.AddSchedule17
