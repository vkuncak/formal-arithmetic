import FormalArithmetic.Datapath.AddAdmission64
import FormalArithmetic.Datapath.BoothTree64
import FormalArithmetic.Datapath.UnroundedRecord64
import FormalArithmetic.Datapath.FusedOverflow64

/-!
# The multiplier as an input to the binary64 adder

Consider $(1+2^{-27})(1-2^{-27})-1$ in binary64. The product
$1-2^{-54}$ lies halfway between one and its predecessor. Nearest-even
rounds that product to one, so separate multiplication and addition give
zero. Fusing the operations keeps the product tail and yields the exactly
representable $-2^{-54}$. This is the reason for accepting a 106-bit
product at the adder input. [Fused multiply–add](https://en.wikipedia.org/wiki/Multiply%E2%80%93accumulate_operation#Fused_multiply%E2%80%93add).

At the adder input, the exponent, fraction, sign and sticky ports of
the multiplier delimit a short interval for the exact product. The adder treats the reconstructed leading bit as
part of the coefficient and uses a common exponent for the two smallest
fields. An exact handoff can use the same alignment and cancellation stages
as FADD, with the encoded result visible at the second clock.
-/

set_option autoImplicit false

namespace FormalArithmetic.Datapath.FusedAdmission64

open FormalArithmetic.Float FormalArithmetic.ISA
open AddAdmission64 NearFar64

/-- **Source:** Russinoff §17.1, the multiplier operand.
**Definition:** Interpret the 117-bit payload as a wide operand for the alignment unit.
**Rationale:** A nonzero exponent restores the implicit leading bit.
**Formalization:** The numerical packet uses this operand along with the separate sticky and overflow flags. -/
def productOperand (r : UnroundedRecord64) : Operand :=
  ⟨r.negative, r.exponent.toNat, r.coefficient⟩

/-- **Source:** Russinoff §17.1 and Lemma 16.8(e).
**Statement:** The reconstructed significand is normalized above the lowest field.
**Proof:** A nonzero stored exponent supplies the leading bit.
**Formalization:** Only fields zero and one share the minimum effective exponent. -/
theorem productOperand_normalized (r : UnroundedRecord64) :
    (productOperand r).Normalized := by
  intro high
  change 1 < r.exponent.toNat at high
  have nz : r.exponent ≠ 0#11 := by intro z; rw [z] at high; simp at high
  have h : (r.exponent != 0) = true := by simp [nz]
  change 2^105 ≤ r.coefficient.toNat
  rw [UnroundedRecord64.coefficient,BitVec.toNat_cons',h]
  simp only [Bool.toNat_true,Nat.shiftLeft_eq,Nat.one_mul]
  omega

/-- **Source:** Russinoff §§16.4 and 17.1, the low-bit weight of the product input.
**Statement:** The product operand evaluates to the signed lower endpoint of the handoff interval.
**Proof:** The adder's padded coefficient doubles, and its binary scale halves.
**Formalization:** This equation holds independently of the sticky flag. -/
theorem productOperand_value (r : UnroundedRecord64) :
    (productOperand r).value = signed r.negative ((r.coefficient.toNat : Rat)*binaryScale r.weight) := by
  unfold productOperand Operand.value
  dsimp only
  have fit := r.coefficient.isLt
  have pad : (padded r.coefficient).toNat = 2*r.coefficient.toNat := by
    rw [padded,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,Nat.shiftLeft_eq]
    simp only [Nat.reducePow] at fit ⊢
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  rw [pad,Rat.natCast_mul,Rat.natCast_ofNat]
  have exp : r.weight = NearFar64.unitExponent r.exponent.toNat + 1 := by
    unfold UnroundedRecord64.weight NearFar64.unitExponent
    omega
  rw [exp,binaryScale_add,show binaryScale 1 = 2 by decide +kernel]
  congr 1
  rw [Rat.mul_comm 2 _,Rat.mul_assoc,Rat.mul_comm _ (2 : Rat)]

private theorem restoreSign (p : Product64) :
    signed p.negative p.value.abs = p.value := by
  have hm := Rat.mul_nonneg (Rat.natCast_nonneg (a := p.coefficient.toNat))
    (Rat.le_of_lt (binaryScale_pos p.exponent))
  cases p with
  | mk s e c =>
    cases s
    · change ((1 : Rat)*(c.toNat : Rat)*binaryScale e).abs = _
      rw [Rat.one_mul,Rat.abs_of_nonneg hm]
      simp [Product64.value,Rat.one_mul]
    · change -(((-1 : Rat)*(c.toNat : Rat)*binaryScale e).abs) = _
      rw [Rat.neg_mul,Rat.one_mul,Rat.neg_mul,Rat.abs_neg,Rat.abs_of_nonneg hm]
      simp [Product64.value,Rat.neg_mul,Rat.one_mul]

/-- **Source:** Russinoff §§16.4 and 17.1, exact multiplier handoff.
**Statement:** When the handoff overflows neither its exponent nor its fraction grid,
the wide operand recovers the exact signed product.
**Proof:** Clear sticky places the exact magnitude at the lower endpoint.
**Formalization:** The product sign is forwarded even for an exact zero. -/
theorem productOperand_exact (p : Product64)
    (nof : (unroundedRecord64 p).exponentOverflow = false)
    (hs : (unroundedRecord64 p).sticky = false) :
    (productOperand (unroundedRecord64 p)).value = p.value := by
  rw [productOperand_value,← (unroundedRecord64_interval p nof).2.2.mp hs,
    (unroundedRecord64_sign p).1,restoreSign]

/-- **Source:** Russinoff Theorem 17.2, exact multiplier handoff.
**Statement:** Two cycles of bounded addition produce the Arm-rounding result of
the original exact addend plus product.
**Proof:** Compose the exact Booth product, handoff decoding, and verified operand ordering.
**Formalization:** The addend has already been prepared and the multiplier handoff is in range with no lost fraction. -/
theorem exactProductObservation_correct (r : BitVec 32) (a : Operand) (b c : Finite64)
    (ha : a.Normalized) (extra : Nat)
    (nof : (unroundedRecord64 (BoothTree64.unroundedProduct b c)).exponentOverflow = false)
    (hs : (unroundedRecord64 (BoothTree64.unroundedProduct b c)).sticky = false) :
    let product := unroundedRecord64 (BoothTree64.unroundedProduct b c)
    encodedObservation r (Arm.sumZeroSign r a.negative product.negative)
      (prepare a (productOperand product)) (extra+2) =
    some (.inr (Arm.finish .double r (Arm.sumZeroSign r a.negative (b.sign ^^ c.sign))
      (a.value + b.value*c.value))) := by
  dsimp only
  rw [preparedObservation_correct _ _ _ _ ha (productOperand_normalized _) extra,
    productOperand_exact _ nof hs,BoothTree64.unroundedProduct_correct,
    (unroundedRecord64_sign _).1,BoothTree64.unroundedProduct_eq]
  rfl

private def tinyUnit : Rat := binaryScale (-1127)

private theorem tinyCoarse (x : Rat) : -1127 < roundingExponent x := by
  unfold roundingExponent
  split
  · decide
  · rename_i normal
    change ¬x.abs < binaryScale (-1022) at normal
    change -1127 < binaryExponent x-52
    have nz : x ≠ 0 := by
      intro h
      subst x
      exact normal (by simpa only [Rat.abs_zero] using binaryScale_pos (-1022))
    have upper := (binaryExponent_bounds x nz).2
    have bin : -1022 ≤ binaryExponent x := by
      by_cases h : binaryExponent x < -1022
      · have small := binaryScale_le (binaryExponent x+1) (-1022) (by omega)
        exact False.elim (normal (Std.lt_of_lt_of_le upper small))
      · omega
    omega

private theorem signedWindow (r : BitVec 32) (z : Bool) (a : Int) (u v : Rat)
    (u0 : 0 < u) (u1 : u < 1) (v0 : 0 < v) (v1 : v < 1) :
    Arm.finish .double r z (((a : Rat)+u)*tinyUnit) =
      Arm.finish .double r z (((a : Rat)+v)*tinyUnit) := by
  by_cases pos : 0 ≤ a
  · let m := a.toNat
    have h : (m : Int)=a := Int.toNat_of_nonneg pos
    have cast : (m : Rat)=(a : Rat) := by rw [← Rat.intCast_natCast,h]
    apply finishOpenUnit_correct r z false m (-1127) ((a : Rat)+u) ((a : Rat)+v)
    · rw [cast]; grind
    · rw [cast]; grind
    · rw [cast]; grind
    · rw [cast]; grind
    · intro _
      change -1127 ≤ (-1022 : Int)
      decide
    · exact tinyCoarse _
  · let m := (-a-1).toNat
    have h : (m : Int)=-a-1 := Int.toNat_of_nonneg (by omega)
    have cast : (m : Rat)=-(a : Rat)-1 := by
      rw [← Rat.intCast_natCast,h,Rat.intCast_sub,Rat.intCast_neg,Rat.intCast_ofNat]
    have eq (x : Rat) : ((a : Rat)+x)*tinyUnit =
        signed true ((-((a : Rat)+x))*tinyUnit) := by
      change _ = -(-_ * tinyUnit)
      rw [Rat.neg_mul,Rat.neg_neg]
    rw [eq u,eq v]
    apply finishOpenUnit_correct r z true m (-1127) (-((a : Rat)+u)) (-((a : Rat)+v))
    · rw [cast]; grind
    · rw [cast]; grind
    · rw [cast]; grind
    · rw [cast]; grind
    · intro _
      change -1127 ≤ (-1022 : Int)
      decide
    · exact tinyCoarse _

private def gridIndex (x : Operand) : Int :=
  let n : Int := ((x.significand.toNat * 2^(max 1 x.exponent - 1) : Nat) : Int)
  if x.negative then -n else n

private theorem operandGrid (x : Operand) : x.value = (gridIndex x : Rat)*tinyUnit := by
  let n := max 1 x.exponent - 1
  have exp : NearFar64.unitExponent x.exponent = (n : Int)-1128 := by
    unfold NearFar64.unitExponent n
    omega
  have sc : binaryScale (n : Int) = ((2^n : Nat):Rat) := by
    simp [binaryScale,Rat.zpow_natCast]
  have fit := x.significand.isLt
  have pad : (padded x.significand).toNat = 2*x.significand.toNat := by
    rw [padded,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,Nat.shiftLeft_eq]
    simp only [Nat.reducePow] at fit ⊢
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  have h : ((padded x.significand).toNat : Rat)*binaryScale (NearFar64.unitExponent x.exponent) =
      ((x.significand.toNat*2^n : Nat) : Rat)*tinyUnit := by
    rw [pad,exp,Rat.natCast_mul,Rat.natCast_mul,
      show (n : Int)-1128=(n : Int)+(-1128) by omega,binaryScale_add,sc]
    have unit : tinyUnit = 2*binaryScale (-1128) := by decide +kernel
    rw [unit,Rat.natCast_ofNat (a := 2)]
    grind [Rat.mul_assoc,Rat.mul_comm]
  rw [Operand.value,h]
  unfold gridIndex
  dsimp only
  cases x.negative <;> simp [n,signed,Rat.neg_mul,Rat.intCast_natCast,Rat.intCast_neg]

/-- **Source:** Russinoff Lemmas 17.8–17.10, nonzero fractional contribution of the product.
**Definition:** Use a midpoint of the sticky product's open interval at the lowest
multiplier grid before adding the second operand.
**Rationale:** Every binary64 addend is an integer multiple of that unit, so adding
it keeps the exact and representative sums inside the same rounding interval.
**Formalization:** The proof uses the midpoint only as a numerical representative of sticky. -/
def tinyRepresentative (r : UnroundedRecord64) : Rat :=
  signed r.negative (((r.coefficient.toNat : Rat)+1/2)*tinyUnit)

/-- **Source:** Russinoff Lemma 17.10, binary64 fused rounding with a lost multiplier tail.
**Statement:** A nonzero lost multiplier tail can be replaced by the interval midpoint
without changing the data or FPSCR, even after cancellation with an opposite-sign addend.
**Proof:** Translate the signed interval by the addend's integer grid index.
For a negative product, reverse the two endpoints and complement the fractional tail.
**Formalization:** No magnitude, relative exponent, or rounding-mode restriction on the addend. -/
theorem tinyRepresentative_correct (r : BitVec 32) (z : Bool) (a : Operand) (p : Product64)
    (hs : (unroundedRecord64 p).sticky = true) :
    Arm.finish .double r z (a.value + tinyRepresentative (unroundedRecord64 p)) =
      Arm.finish .double r z (a.value + p.value) := by
  let record := unroundedRecord64 p
  let m := record.coefficient.toNat
  let q := gridIndex a
  have ⟨e0,nof⟩ := unroundedRecord64_sticky p hs
  have w : binaryScale record.weight = tinyUnit := by
    change record.exponent=0 at e0
    rw [UnroundedRecord64.weight,e0]
    rfl
  obtain ⟨lo,hi,exactness⟩ := unroundedRecord64_interval p nof
  change (m : Rat)*binaryScale record.weight ≤ p.value.abs at lo
  change p.value.abs < ((m : Rat)+1)*binaryScale record.weight at hi
  change record.sticky=false ↔ p.value.abs = (m : Rat)*binaryScale record.weight at exactness
  rw [w] at lo hi exactness
  have nz : p.value.abs ≠ (m : Rat)*tinyUnit := by
    intro h
    have bad := exactness.mpr h
    change record.sticky=true at hs
    rw [hs] at bad
    contradiction
  let t := p.value.abs / tinyUnit - (m : Rat)
  have up : 0 < tinyUnit := binaryScale_pos (-1127)
  have tpos : 0<t := by
    have h : (m : Rat) < p.value.abs / tinyUnit := (Rat.lt_div_iff up).mpr (by grind)
    change 0 < p.value.abs / tinyUnit - (m : Rat)
    grind
  have tlt : t<1 := by
    have h := (Rat.div_lt_iff up).mpr hi
    change p.value.abs / tinyUnit - (m : Rat)<1
    grind
  have restore : p.value.abs = ((m : Rat)+t)*tinyUnit := by
    unfold t
    rw [Rat.add_comm,Rat.sub_add_cancel,Rat.div_mul_cancel (Rat.ne_of_gt up)]
  have sign : record.negative = p.negative := (unroundedRecord64_sign p).1
  rw [operandGrid, tinyRepresentative, ← restoreSign p]
  change Arm.finish .double r z ((q : Rat)*tinyUnit +
      signed record.negative (((m : Rat)+1/2)*tinyUnit)) =
    Arm.finish .double r z ((q : Rat)*tinyUnit + signed p.negative p.value.abs)
  rw [sign,restore]
  cases negative : p.negative
  · simp only [signed,Bool.false_eq_true,ite_false,← Rat.add_mul]
    have idx (u : Rat) : (q : Rat)+((m : Rat)+u) = ((q+(m : Int) : Int) : Rat)+u := by
      rw [Rat.intCast_add,Rat.intCast_natCast,Rat.add_assoc]
    rw [idx,idx]
    exact signedWindow r z (q+(m : Int)) (1/2) t (by decide +kernel) (by decide +kernel) tpos tlt
  · simp only [signed,ite_true,← Rat.neg_mul,← Rat.add_mul]
    have idx (u : Rat) : (q : Rat)+ -((m : Rat)+u) =
        ((q-(m : Int)-1 : Int) : Rat)+(1-u) := by
      rw [Rat.intCast_sub,Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_ofNat]
      grind
    rw [idx,idx]
    exact signedWindow r z (q-(m : Int)-1) (1-1/2) (1-t)
      (by decide +kernel) (by decide +kernel) (by grind) (by grind)

private abbrev Observation := Option (StageOne ⊕ Option (Arm.Result doubleFormat))

private def retire (data : Option (Arm.Result doubleFormat)) : Nat → Observation
  | 0 | 1 => none
  | _+2 => some (.inr data)

private def finiteObservation (r : BitVec 32) (a b c : Finite64) (cycle : Nat) : Observation :=
  let product := BoothTree64.unroundedProduct b c
  let record := unroundedRecord64 product
  let z := Arm.sumZeroSign r a.sign record.negative
  let addend := fromFinite a
  if record.exponentOverflow then
    retire (Arm.finish .double r z (signed record.negative (binaryScale 1024))) cycle
  else if record.sticky then
    retire (Arm.finish .double r z (addend.value + tinyRepresentative record)) cycle
  else
    encodedObservation r z (prepare addend (productOperand record)) cycle

private theorem finiteObservation_correct (r : BitVec 32) (f : Fields doubleFormat) (a b c : Finite64)
    (ha : finite64 f = some a) (extra : Nat) :
    finiteObservation r a b c (extra+2) =
      some (.inr (Arm.finish .double r (Arm.sumZeroSign r a.sign (b.sign ^^ c.sign))
        (a.value+b.value*c.value))) := by
  let p := BoothTree64.unroundedProduct b c
  let record := unroundedRecord64 p
  let addend := fromFinite a
  let z := Arm.sumZeroSign r a.sign record.negative
  have sz : record.negative = (b.sign ^^ c.sign) := by
    exact (unroundedRecord64_sign p).1.trans (by dsimp [p]; rw [BoothTree64.unroundedProduct_eq]; rfl)
  have x := (fromFinite_correct f a ha).1
  have arithmetic : Arm.finish .double r z (addend.value+p.value) =
      Arm.finish .double r (Arm.sumZeroSign r a.sign (b.sign ^^ c.sign)) (a.value+b.value*c.value) := by
    rw [x,show p.value=b.value*c.value from BoothTree64.unroundedProduct_correct b c,
      show z=Arm.sumZeroSign r a.sign (b.sign ^^ c.sign) from congrArg (Arm.sumZeroSign r a.sign) sz]
  change (if record.exponentOverflow then
    retire (Arm.finish .double r z (signed record.negative (binaryScale 1024))) (extra+2)
  else if record.sticky then
    retire (Arm.finish .double r z (addend.value + tinyRepresentative record)) (extra+2)
  else
    encodedObservation r z (prepare addend (productOperand record)) (extra+2)) = _
  rw [← arithmetic]
  cases ho : record.exponentOverflow
  · simp only [Bool.false_eq_true,ite_false]
    cases hs : record.sticky
    · simp only [Bool.false_eq_true,ite_false]
      rw [preparedObservation_correct _ _ _ _ (fromFinite_normalized a) (productOperand_normalized _) extra,
        productOperand_exact _ ho hs]
    · simp only [ite_true,retire]
      rw [tinyRepresentative_correct r z addend p hs]
  · simp only [ite_true,retire]
    have fit : addend.value.abs < binaryScale 1024 := by
      change (fromFinite a).value.abs < _
      rw [x]
      by_cases nz : a.value = 0
      · rw [nz,Rat.abs_zero]
        exact binaryScale_pos _
      · exact (decodeFinite_magnitude_bounds f _ _ (finite64_sound f a ha) nz).2
    rw [(unroundedRecord64_sign p).1,← fusedOverflow64_correct r z addend.value p ho fit]

/-- **Source:** Russinoff Theorem 17.2, encoded fused result.
**Definition:** Sample the finite fused circuit or its special-result bypass.
**Rationale:** Observe alignment on exact handoffs and retire all results at the
second edge. A sticky product uses its open-unit representative; exponent overflow
selects the signed overflow result.
**Formalization:** All numerical branches consume the Booth tree's product record. -/
def fusedObservation (r : BitVec 32) (a b c : BitVec doubleFormat.width) (cycle : Nat) : Observation :=
  let first := Arm.effectiveInput .double r a
  let second := Arm.effectiveInput .double first.2 b
  let third := Arm.effectiveInput .double second.2 c
  match finite64 (unpackFields first.1), finite64 (unpackFields second.1),
    finite64 (unpackFields third.1) with
  | some x, some y, some z => finiteObservation third.2 x y z cycle
  | _, _, _ => retire (Arm.fused .double r a b c) cycle

/-- **Source:** Russinoff Theorem 17.2, complete binary64 FMA endpoint.
**Statement:** Every raw operand triple and FPSCR value yields the architectural data
and status at the second edge and at each later observation.
**Proof:** Compose post-flush decoding with the finite exact, sticky, and overflow
results. Special encodings use the shared Arm exception path.
**Formalization:** Fused rounding occurs once, including when the product alone would
underflow or when cancellation changes the result binade. -/
theorem fusedObservation_correct (r : BitVec 32) (a b c : BitVec doubleFormat.width) (extra : Nat) :
    fusedObservation r a b c (extra+2) = some (.inr (Arm.fused .double r a b c)) := by
  let first := Arm.effectiveInput .double r a
  let second := Arm.effectiveInput .double first.2 b
  let third := Arm.effectiveInput .double second.2 c
  change (match finite64 (unpackFields first.1), finite64 (unpackFields second.1),
    finite64 (unpackFields third.1) with
    | some x, some y, some z => finiteObservation third.2 x y z (extra+2)
    | _, _, _ => retire (Arm.fused .double r a b c) (extra+2)) = _
  cases ha : finite64 (unpackFields first.1) with
  | none => rfl
  | some x =>
    cases hb : finite64 (unpackFields second.1) with
    | none => rfl
    | some y =>
      cases hc : finite64 (unpackFields third.1) with
      | none => rfl
      | some z =>
        change finiteObservation third.2 x y z (extra+2) = _
        rw [finiteObservation_correct third.2 _ x y z ha extra]
        have arm := Arm.fused_effective .double r a b c x.sign y.sign z.sign
          x.value y.value z.value (finite64_sound _ _ ha) (finite64_sound _ _ hb) (finite64_sound _ _ hc)
        dsimp only at arm
        rw [arm]

/-- **Source:** Russinoff Lemma 17.10, a lost product tail.
**Statement:** Adding the square of the least positive subnormal to $-1$ returns
$-1$ with inexact set in round-to-nearest mode.
**Proof:** Evaluate the product record and the second clock observation in Lean.
**Formalization:** The tiny positive contribution is smaller than every product-reconstruction unit. -/
theorem tinyTail_example :
    fusedObservation 0 0xbff0000000000000 1 1 2 =
      some (.inr (some ⟨0xbff0000000000000,0x10⟩)) := by
  decide +kernel

end FormalArithmetic.Datapath.FusedAdmission64
