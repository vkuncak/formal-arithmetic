import FormalArithmetic.Datapath.Multiply64
import FormalArithmetic.Float.EncodeRounded

/-!
# The 117-bit binary64 multiplier handoff

When a product feeds a fused addition, the adder needs to distinguish an
exactly represented value from one with a nonzero tail. An intermediate
binary64 rounding could erase that distinction. The multiplier instead
sends a 117-bit payload (sign, 11 exponent bits and 105 fraction bits) plus
separate exponent-overflow and sticky signals. This is an internal format.
For instance, an all-ones exponent field can describe a finite product.

On the normal path the implicit leading bit restores the full 106-bit
product. Below the normal boundary the fraction field records a magnitude
on the $2^{-1127}$ grid. Its upper 53 fraction bits reach down to
$2^{-1075}$, one place below binary64 subnormal spacing. Sticky distinguishes
a product exactly on the finer grid from one strictly between the stored
point and its successor. Squaring the smallest positive binary64 subnormal
illustrates the difference. The product $2^{-2148}$ is below the first
positive grid point. Its stored coefficient is zero and sticky is set.

`FormalArithmetic.Datapath.unroundedRecord64_interval` expresses both
possibilities as a bound on the *exact magnitude* when exponent overflow is
clear. On overflow the contract of Lemma 16.8 retains the sign and asserts
the overflow signal. The model places zero in the now unspecified exponent
and fraction slices.
-/

set_option autoImplicit false

namespace FormalArithmetic.Datapath

open FormalArithmetic.Float

/-- **Source:** Russinoff §16.4, Lemma 16.8, finite product.
**Definition:** The multiplier's unrounded finite result sent to the fused adder.
**Rationale:** The exponent and significand are written independently of architectural rounding.
**Formalization:** The last two bits are separate from the 117-bit payload. -/
structure UnroundedRecord64 where
  negative : Bool
  exponent : BitVec 11
  fraction : BitVec 105
  sticky : Bool
  exponentOverflow : Bool

/-- **Source:** Russinoff §16.4, 117-bit result format.
**Definition:** Place sign at bit 116, exponent at bits 115 through 105, and fraction below.
**Rationale:** Concatenation keeps the metadata next to its exact coefficient.
**Formalization:** Sticky and overflow have independent output ports. -/
def UnroundedRecord64.payload (r : UnroundedRecord64) : BitVec 117 :=
  BitVec.cons r.negative (r.exponent ++ r.fraction)

private def shiftCoefficient (n : Nat) (k : Int) : Nat × Bool :=
  if k<0 then (n >>> (-k).toNat, n % 2^(-k).toNat != 0)
  else (n <<< k.toNat, false)

private theorem natScale (k : Nat) : binaryScale (k : Int) = ((2^k : Nat) : Rat) := by
  simp [binaryScale,Rat.zpow_natCast,Rat.natCast_pow]

private theorem scale_one (k : Int) : binaryScale k * binaryScale (-k) = 1 := by
  rw [← binaryScale_add,Int.add_right_neg]
  rfl

private theorem lowerOfDivision (a b : Rat) (pos : 0<b) {c : Rat} (h : c*b≤a) :
    c≤a/b := Rat.not_lt.mp fun contra => (Rat.not_lt.mpr h) ((Rat.div_lt_iff pos).mp contra)

private theorem shiftCoefficient_correct (n : Nat) (k : Int) :
    let z := shiftCoefficient n k
    let a := (n : Rat)*binaryScale k
    (z.1 : Rat) ≤ a ∧ a < (z.1 : Rat)+1 ∧ (z.2=false ↔ a=(z.1 : Rat)) := by
  by_cases neg : k<0
  · let m := (-k).toNat
    let d : Nat := 2^m
    have km : (m : Int) = -k := by dsimp [m]; omega
    have dp : 0<d := Nat.two_pow_pos _
    have dr : 0<(d : Rat) := Rat.natCast_lt_natCast.mpr dp
    have dscale : binaryScale (-k)=(d : Rat) := by rw [← km,natScale]
    have eq : (n : Rat)*binaryScale k=(n : Rat)/(d : Rat) := by
      have hm : ((n : Rat)*binaryScale k)*(d : Rat) = (n : Rat) := by
        rw [Rat.mul_assoc,← dscale,scale_one,Rat.mul_one]
      exact (Rat.mul_div_cancel (Rat.ne_of_gt dr)).symm.trans (congrArg (· / (d : Rat)) hm)
    have hn : n/d*d + n%d = n := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod n d
    have hm := Nat.mod_lt n dp
    simp only [shiftCoefficient,neg,ite_true,Nat.shiftRight_eq_div_pow]
    change ((n/d : Nat) : Rat) ≤ (n:Rat)*binaryScale k ∧
      (n:Rat)*binaryScale k < ((n/d : Nat) : Rat)+1 ∧ ((n%d != 0)=false ↔ _)
    rw [eq]
    constructor
    · apply lowerOfDivision _ _ dr
      rw [← Rat.natCast_mul]
      exact Rat.natCast_le_natCast.mpr (by omega)
    constructor
    · apply (Rat.div_lt_iff dr).mpr
      rw [← Rat.natCast_ofNat (a := 1),← Rat.natCast_add,← Rat.natCast_mul,Nat.add_mul,Nat.one_mul]
      exact Rat.natCast_lt_natCast.mpr (by omega)
    · change ((n%d != 0)=false ↔ (n:Rat)/(d:Rat)=((n/d : Nat):Rat))
      rw [bne_eq_false_iff_eq]
      constructor
      · intro hmod
        have hd : ((n/d : Nat) : Rat)*(d : Rat) = (n : Rat) := by
          rw [← Rat.natCast_mul]
          exact Rat.natCast_inj.mpr (by omega)
        rw [← hd,Rat.mul_div_cancel (Rat.ne_of_gt dr)]
      · intro eq'
        have hp := congrArg (· * (d : Rat)) eq'
        rw [Rat.div_mul_cancel (Rat.ne_of_gt dr),← Rat.natCast_mul] at hp
        have eqn := Rat.natCast_inj.mp hp
        omega
  · have km : (k.toNat : Int)=k := Int.toNat_of_nonneg (by omega)
    have eq : (n : Rat)*binaryScale k = ((n <<< k.toNat : Nat):Rat) := by
      have he := (natScale k.toNat)
      rw [km] at he
      rw [he,Nat.shiftLeft_eq,Rat.natCast_mul]
    simp only [shiftCoefficient,neg,ite_false,eq]
    exact ⟨Rat.le_refl,by grind,by simp⟩

private theorem magnitude_eq (p : Product64) :
    p.value.abs = (p.coefficient.toNat : Rat)*binaryScale p.exponent := by
  let m := (p.coefficient.toNat : Rat)*binaryScale p.exponent
  have h : 0≤m := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (binaryScale_pos _))
  cases p with
  | mk s e a =>
    cases s
    · simpa only [Product64.value, Bool.false_eq_true, ite_false, Rat.one_mul] using Rat.abs_of_nonneg h
    · change ((-1 : Rat)*(a.toNat : Rat)*binaryScale e).abs = _
      rw [Rat.neg_mul,Rat.one_mul,Rat.neg_mul,Rat.abs_of_nonpos (by grind : -m≤0),Rat.neg_neg]

/-- **Source:** Russinoff §16.4, the finite product binade.
**Definition:** Add the leading coefficient's position to the low-bit weight.
**Rationale:** The leading one determines the stored exponent.
**Formalization:** The value describes the binade when the coefficient is nonzero. -/
def Product64.leadingExponent (p : Product64) : Int := p.exponent + p.coefficient.toNat.log2

/-- **Source:** Russinoff §§16.3–16.4, finite multiplier record.
**Definition:** Emit the finite binary64 fused-adder record before final precision rounding.
**Rationale:** A left shift constructs the normalized coefficient. A right
shift into the low grid preserves sticky when the exact product is tiny.
**Formalization:** Numeric exponent overflow occurs at exponent 1025 or above. -/
def unroundedRecord64 (p : Product64) : UnroundedRecord64 :=
  let n := p.coefficient.toNat
  let e := p.leadingExponent
  if n=0 then ⟨p.negative,0,0,false,false⟩
  else if 1025≤e then ⟨p.negative,0,0,false,true⟩
  else if e < -1022 then
    let low := shiftCoefficient n (p.exponent+1127)
    ⟨p.negative,0,BitVec.ofNat 105 low.1,low.2,false⟩
  else
    ⟨p.negative,BitVec.ofInt 11 (e+1023),BitVec.ofNat 105 (n <<< (105-n.log2)),false,false⟩

private theorem binade (p : Product64) (nz : p.coefficient.toNat ≠ 0) :
    binaryScale (p.leadingExponent) ≤ p.value.abs ∧ p.value.abs < binaryScale (p.leadingExponent+1) := by
  let n := p.coefficient.toNat
  have bounds := (Nat.log2_eq_iff nz).mp (rfl : n.log2=n.log2)
  rw [magnitude_eq]
  unfold Product64.leadingExponent
  constructor
  · rw [Int.add_comm,binaryScale_add,natScale]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr bounds.1)
      (Rat.le_of_lt (binaryScale_pos _))
  · rw [show p.exponent+(n.log2 : Int)+1=((n.log2+1 : Nat):Int)+p.exponent by omega,binaryScale_add,natScale]
    exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr bounds.2) (binaryScale_pos _)

/-- **Source:** Russinoff Lemma 16.8(c), sign of the finite product.
**Statement:** The output sign is the product sign, which for a nonzero
coefficient is also the comparison of the exact product with zero.
**Proof:** Every record branch forwards the sign. The magnitude is positive
because the coefficient and its binary weight are positive.
**Formalization:** A zero product still forwards its signed-zero metadata. -/
theorem unroundedRecord64_sign (p : Product64) :
    (unroundedRecord64 p).negative = p.negative ∧
    (p.coefficient.toNat ≠ 0 → (p.negative = true ↔ p.value < 0)) := by
  constructor
  · unfold unroundedRecord64
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  · intro nz
    have hp : 0 < (p.coefficient.toNat : Rat)*binaryScale p.exponent :=
      Rat.mul_pos (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero nz)) (binaryScale_pos _)
    cases p with
    | mk s e c =>
      cases s
      · change false = true ↔ (1 : Rat)*(c.toNat : Rat)*binaryScale e < 0
        rw [Rat.one_mul]
        simp only [Bool.false_eq_true, false_iff]
        exact Rat.not_lt.mpr (Rat.le_of_lt hp)
      · change true = true ↔ (-1 : Rat)*(c.toNat : Rat)*binaryScale e < 0
        rw [Rat.neg_mul,Rat.one_mul,Rat.neg_mul]
        simp only [true_iff]
        grind

/-- **Source:** Russinoff Lemma 16.8(d), high exponent.
**Statement:** The exponent-overflow indicator gives the specified lower bound on the product.
**Proof:** The indicator is raised only above the last supported exponent.
**Formalization:** Finite zero always has the indicator clear. -/
theorem unroundedRecord64_overflow (p : Product64) (h : (unroundedRecord64 p).exponentOverflow = true) :
    binaryScale 1025 ≤ p.value.abs := by
  unfold unroundedRecord64 at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i nz
    split at h
    · rename_i big
      exact Rat.le_trans (binaryScale_le _ _ big) (binade p nz).1
    · split at h <;> contradiction

/-- **Source:** Russinoff Lemma 16.8(e), normal product handoff.
**Statement:** The exponent and fraction reconstruct the full product with no lost bit.
**Proof:** Move the leading one to bit 105. Dropping it leaves the stored fraction.
**Formalization:** The allowed exponent interval includes numerical use of field 2047. -/
theorem unroundedRecord64_normal (p : Product64) (nz : p.coefficient.toNat ≠ 0)
    (lo : -1022 ≤ p.leadingExponent) (hi : p.leadingExponent < 1025) :
    let r := unroundedRecord64 p
    r.negative = p.negative ∧ r.exponentOverflow = false ∧ r.sticky = false ∧
      (r.exponent.toNat : Int) = p.leadingExponent + 1023 ∧
      p.value.abs = (1 + (r.fraction.toNat : Rat)/2^105) *
        binaryScale ((r.exponent.toNat : Int)-1023) := by
  let n := p.coefficient.toNat
  let sh := 105-n.log2
  let q := n <<< sh
  have nmax := p.coefficient.isLt
  have nn := (Nat.log2_eq_iff nz).mp (rfl : n.log2=n.log2)
  have nl : n.log2≤105 := by
    apply Nat.le_of_not_gt
    intro c
    have lb := Nat.pow_le_pow_right (by decide : 0<2) (show 106≤n.log2 by omega)
    exact (Nat.not_lt.mpr (Nat.le_trans lb nn.1)) nmax
  have pe : n.log2+sh=105 := by dsimp [sh]; omega
  have qlo : 2^105≤q := by
    rw [← pe,Nat.pow_add,show q=n*2^sh by simp [q,Nat.shiftLeft_eq]]
    exact Nat.mul_le_mul_right _ nn.1
  have qhi : q<2^106 := by
    have pe' : n.log2+1+sh=106 := by omega
    rw [← pe',Nat.pow_add,show q=n*2^sh by simp [q,Nat.shiftLeft_eq]]
    exact Nat.mul_lt_mul_of_pos_right nn.2 (Nat.two_pow_pos _)
  have frac : q%2^105=q-2^105 := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le qlo
    rw [ht,Nat.add_mod_left,Nat.mod_eq_of_lt]
    · omega
    · change t<40564819207303340847894502572032
      simp only [Nat.reducePow] at qhi ht
      omega
  unfold unroundedRecord64
  dsimp only
  rw [ite_eq_right nz,ite_eq_right (Int.not_le.mpr hi),ite_eq_right (Int.not_lt.mpr lo)]
  dsimp only
  have exponent : ((BitVec.ofInt 11 (p.leadingExponent+1023)).toNat : Int) = p.leadingExponent+1023 := by
    rw [BitVec.toNat_ofInt]
    omega
  refine ⟨rfl,rfl,rfl,exponent,?_⟩
  rw [exponent,show p.leadingExponent+1023-1023=p.leadingExponent by omega,BitVec.toNat_ofNat]
  change p.value.abs=(1+((q%2^105:Nat):Rat)/2^105)*binaryScale (p.leadingExponent)
  rw [frac,magnitude_eq]
  have hq : (q : Rat) = (n : Rat)*binaryScale (sh : Int) := by
    rw [show q=n*2^sh by simp [q,Nat.shiftLeft_eq],Rat.natCast_mul,natScale]
  have h₀ : 0 < (2^105 : Rat) := by decide +kernel
  have coeff : (1:Rat)+((q-2^105:Nat):Rat)/2^105=(q:Rat)/2^105 := by
    have hc : ((q-2^105:Nat):Rat)+((2^105:Nat):Rat)=(q:Rat) := by
      rw [← Rat.natCast_add,Nat.sub_add_cancel qlo]
    have he : ((q-2^105:Nat):Rat)=(q:Rat)-((2^105:Nat):Rat) := by
      rw [← hc,Rat.add_sub_cancel]
    rw [he]
    have powCast : ((2^105 : Nat):Rat) = (2^105:Rat) := Rat.natCast_pow _ _
    rw [powCast]
    let d : Rat := 2^105
    have hn := Rat.ne_of_gt h₀
    have equal : (1 + ((q : Rat)-d)/d)*d=((q:Rat)/d)*d := by
      rw [Rat.add_mul,Rat.one_mul,Rat.div_mul_cancel hn,Rat.div_mul_cancel hn,Rat.add_comm,
        Rat.sub_add_cancel]
    have divided := congrArg (· / d) equal
    change (1 + ((q : Rat)-d)/d)*d/d=((q:Rat)/d)*d/d at divided
    rw [Rat.mul_div_cancel hn,Rat.mul_div_cancel hn] at divided
    exact divided
  rw [coeff,hq,show (2^105:Rat)=binaryScale 105 from (natScale 105).symm.trans
    (Rat.natCast_pow _ _)]
  have e : p.leadingExponent = 105 + (p.exponent-(sh : Int)) := by
    unfold Product64.leadingExponent
    change p.exponent+(n.log2 : Int)=_
    omega
  conv => rhs; rw [e,binaryScale_add,← Rat.mul_assoc,
    Rat.div_mul_cancel (Rat.ne_of_gt (binaryScale_pos 105))]
  rw [Rat.mul_assoc,← binaryScale_add,show (sh : Int)+(p.exponent-(sh : Int))=p.exponent by omega]

private theorem tinyCoefficient (p : Product64) (nz : p.coefficient.toNat ≠ 0)
    (small : p.leadingExponent < -1022) :
    let c := shiftCoefficient p.coefficient.toNat (p.exponent+1127)
    c.1 < 2^105 ∧
    (c.1 : Rat)*binaryScale (-1127) ≤ p.value.abs ∧
    p.value.abs < ((c.1 : Rat)+1)*binaryScale (-1127) ∧
    (c.2 = false ↔ p.value.abs = (c.1 : Rat)*binaryScale (-1127)) := by
  dsimp only
  let c := shiftCoefficient p.coefficient.toNat (p.exponent+1127)
  let y := (p.coefficient.toNat : Rat)*binaryScale (p.exponent+1127)
  let unit := binaryScale (-1127)
  have product : y*unit = p.value.abs := by
    rw [magnitude_eq]
    unfold y unit
    rw [Rat.mul_assoc,← binaryScale_add,show p.exponent+1127+(-1127)=p.exponent by omega]
  obtain ⟨lo, hi, exactness⟩ := shiftCoefficient_correct p.coefficient.toNat (p.exponent+1127)
  change (c.1 : Rat) ≤ y at lo
  change y < (c.1 : Rat)+1 at hi
  change c.2 = false ↔ y = (c.1 : Rat) at exactness
  have de := binaryScale_pos (-1127)
  have yl : y < ((2^105 : Nat) : Rat) := by
    apply (Rat.mul_lt_mul_right de).mp
    change y*unit < _
    rw [product,← natScale 105,← binaryScale_add]
    exact Std.lt_of_lt_of_le (binade p nz).2 (binaryScale_le _ _ (by omega))
  refine ⟨Rat.natCast_lt_natCast.mp (Std.lt_of_le_of_lt lo yl),?_,?_,?_⟩
  · rw [← product]
    exact Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt de)
  · rw [← product]
    exact Rat.mul_lt_mul_of_pos_right hi de
  · rw [← product,exactness]
    constructor
    · intro h
      rw [h]
    · intro h
      have := congrArg (· / unit) h
      change y*unit/unit = (c.1 : Rat)*unit/unit at this
      rw [Rat.mul_div_cancel (Rat.ne_of_gt de),Rat.mul_div_cancel (Rat.ne_of_gt de)] at this
      exact this

/-- **Source:** Russinoff Lemma 16.8(f), the tiny unrounded result.
**Statement:** The high 53 fraction bits enclose the exact magnitude in
one interval. Equality at the lower endpoint requires all lower bits and sticky to be zero.
**Proof:** Euclidean division divides the 105-bit coefficient into the two slices.
The discarded tail lies within a single low-bit unit.
**Formalization:** The high slice uses unit $2^{-1075}$ and the lower slice has 52 bits. -/
theorem unroundedRecord64_tiny (p : Product64) (nz : p.coefficient.toNat ≠ 0)
    (small : p.leadingExponent < -1022) :
    let r := unroundedRecord64 p
    let high : Nat := r.fraction.toNat / 2^52
    r.negative = p.negative ∧ r.exponentOverflow = false ∧ r.exponent = 0 ∧
      (high : Rat)*binaryScale (-1075) ≤ p.value.abs ∧
      p.value.abs < ((high : Rat)+1)*binaryScale (-1075) ∧
      (p.value.abs = (high : Rat)*binaryScale (-1075) ↔
        r.fraction.toNat % 2^52 = 0 ∧ r.sticky = false) := by
  let c := shiftCoefficient p.coefficient.toNat (p.exponent+1127)
  obtain ⟨fit,lo,hi,exactness⟩ := tinyCoefficient p nz small
  have frac : (BitVec.ofNat 105 c.1).toNat = c.1 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  unfold unroundedRecord64
  dsimp only
  rw [ite_eq_right nz,ite_eq_right (show ¬1025≤p.leadingExponent by omega),ite_eq_left small]
  dsimp only
  change p.negative = p.negative ∧ false = false ∧ (0 : BitVec 11) = 0 ∧ _
  refine ⟨rfl,rfl,rfl,?_⟩
  rw [frac]
  let high := c.1 / 2^52
  let low := c.1 % 2^52
  let d : Nat := 2^52
  let unit := binaryScale (-1127)
  have eq : high*d+low=c.1 := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod c.1 d
  have lower : high*d ≤ c.1 := by omega
  have upper : c.1+1 ≤ (high+1)*d := by
    have lowFit : low < d := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have w : binaryScale (-1075) = (d : Rat)*unit := by
    rw [← natScale 52,← binaryScale_add]
    rfl
  have hmul (a : Nat) : (a : Rat)*binaryScale (-1075) = ((a*d : Nat) : Rat)*unit := by
    rw [w,Rat.natCast_mul,Rat.mul_assoc]
  change (high : Rat)*binaryScale (-1075) ≤ p.value.abs ∧
    p.value.abs < ((high : Rat)+1)*binaryScale (-1075) ∧
    (p.value.abs=(high : Rat)*binaryScale (-1075) ↔ low=0 ∧ c.2=false)
  rw [← Rat.natCast_ofNat (a := 1),← Rat.natCast_add,hmul,hmul]
  have up := Rat.natCast_le_natCast.mpr upper
  rw [Rat.natCast_add,Rat.natCast_ofNat] at up
  refine ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr lower)
    (Rat.le_of_lt (binaryScale_pos _))) lo, Std.lt_of_lt_of_le hi
      (Rat.mul_le_mul_of_nonneg_right up (Rat.le_of_lt (binaryScale_pos _))),?_⟩
  constructor
  · intro he
    have hl : high*d = c.1 := by
      rw [he] at lo
      have compare := Rat.not_lt.mpr lo
      have le : c.1 ≤ high*d := by
        apply Nat.le_of_not_gt
        intro h
        exact compare (Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr h) (binaryScale_pos _))
      exact Nat.le_antisymm lower le
    have hz : low = 0 := by
      apply Nat.add_left_cancel (n := high*d)
      rw [Nat.add_zero,eq,hl]
    change c.2 = false ↔ p.value.abs = (c.1 : Rat)*unit at exactness
    exact ⟨hz, exactness.mpr (by rw [he,hl])⟩
  · rintro ⟨hl,hs⟩
    have equal : high*d = c.1 := by
      simpa only [hl,Nat.add_zero] using eq
    rw [equal]
    change c.2 = false ↔ p.value.abs = (c.1 : Rat)*unit at exactness
    exact exactness.mp hs

/-- **Source:** Russinoff §§16.4 and 17.1, interpretation of the multiplier handoff.
**Definition:** Restore the record's hidden bit when the exponent is nonzero.
**Rationale:** Tiny records use the low grid without adding a leading bit.
**Formalization:** Read the 106-bit coefficient independently of overflow. -/
def UnroundedRecord64.coefficient (r : UnroundedRecord64) : BitVec 106 :=
  BitVec.cons (r.exponent != 0) r.fraction

/-- **Source:** Russinoff §17.1, effective shift grid for the product.
**Definition:** Decode the low-bit exponent shared by the two smallest fields.
**Rationale:** The tiny and smallest normal fields share the same fraction weights.
**Formalization:** This is the grid of the restored coefficient before the adder's low zero is appended. -/
def UnroundedRecord64.weight (r : UnroundedRecord64) : Int :=
  ((max 1 r.exponent.toNat : Nat) : Int)-1128

/-- **Source:** Russinoff §§16.4 and 17.1, unrounded product input.
**Statement:** A handoff with overflow clear bounds the exact magnitude in one unit
of the record's grid. Sticky is clear exactly at the lower endpoint.
**Proof:** The normalized product has no lost bit. The tiny path supplies a floor
and a nonzero-tail test, and either signed zero has all coefficient bits clear.
**Formalization:** The contract can be used before binary64 addition or final rounding. -/
theorem unroundedRecord64_interval (p : Product64)
    (nof : (unroundedRecord64 p).exponentOverflow = false) :
    let r := unroundedRecord64 p
    let a := (r.coefficient.toNat : Rat)
    let u := binaryScale r.weight
    a*u ≤ p.value.abs ∧ p.value.abs < (a+1)*u ∧
      (r.sticky = false ↔ p.value.abs = a*u) := by
  dsimp only
  let r := unroundedRecord64 p
  let a := (r.coefficient.toNat : Rat)
  let u := binaryScale r.weight
  change a*u ≤ p.value.abs ∧ p.value.abs < (a+1)*u ∧
    (r.sticky = false ↔ p.value.abs = a*u)
  have exactFloor (h : p.value.abs = a*u) (hs : r.sticky = false) :
      a*u ≤ p.value.abs ∧ p.value.abs < (a+1)*u ∧
        (r.sticky = false ↔ p.value.abs = a*u) := by
    rw [h]
    exact ⟨Rat.le_refl, Rat.mul_lt_mul_of_pos_right (by grind) (binaryScale_pos _),
      ⟨fun _ => rfl, fun _ => hs⟩⟩
  by_cases nz : p.coefficient.toNat ≠ 0
  · have high : p.leadingExponent < 1025 := by
      apply Int.lt_of_not_ge
      intro h
      simp only [unroundedRecord64,ite_eq_right nz,ite_eq_left h] at nof
      contradiction
    by_cases small : p.leadingExponent < -1022
    · let c := shiftCoefficient p.coefficient.toNat (p.exponent+1127)
      obtain ⟨fit,lower,upper,exactness⟩ := tinyCoefficient p nz small
      have hr : r = ⟨p.negative,0,BitVec.ofNat 105 c.1,c.2,false⟩ := by
        unfold r unroundedRecord64
        dsimp only
        rw [ite_eq_right nz,ite_eq_right (Int.not_le.mpr high),ite_eq_left small]
      have ca : r.coefficient.toNat = c.1 := by
        rw [hr,UnroundedRecord64.coefficient,BitVec.toNat_cons']
        simp only [bne_self_eq_false,Bool.toNat_false,Nat.shiftLeft_eq,Nat.zero_mul,Nat.zero_add,
          BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt fit
      have cu : r.weight = -1127 := by rw [hr]; rfl
      have cs : r.sticky = c.2 := by rw [hr]
      simp only [a,u,ca,cu,cs]
      exact ⟨lower,upper,exactness⟩
    · obtain ⟨_, _, hs, exponent, hv⟩ := unroundedRecord64_normal p nz (Int.not_lt.mp small) high
      change r.sticky = false at hs
      have epos : 0 < r.exponent.toNat := by
        change (r.exponent.toNat : Int)=p.leadingExponent+1023 at exponent
        omega
      have en : (r.exponent != 0) = true := by
        have no : r.exponent ≠ 0#11 := by
          intro e
          rw [e] at epos
          simp at epos
        simp [no]
      have ca : a = (2^105 : Rat) + (r.fraction.toNat : Rat) := by
        unfold a UnroundedRecord64.coefficient
        rw [BitVec.toNat_cons',en]
        simp only [Bool.toNat_true,Nat.shiftLeft_eq,Nat.one_mul,Rat.natCast_add]
        rw [Rat.natCast_pow,Rat.natCast_ofNat]
      have cu : r.weight+105 = (r.exponent.toNat : Int)-1023 := by
        rw [UnroundedRecord64.weight,Nat.max_eq_right epos]
        omega
      have ud : binaryScale ((r.exponent.toNat : Int)-1023) = u*(2^105 : Rat) := by
        rw [← cu,binaryScale_add,show binaryScale 105 = (2^105 : Rat) from
          (natScale 105).trans (Rat.natCast_pow _ _)]
      apply exactFloor _ hs
      change p.value.abs = (1 + (r.fraction.toNat : Rat)/2^105) *
        binaryScale ((r.exponent.toNat : Int)-1023) at hv
      rw [hv,ud,Rat.mul_comm u,← Rat.mul_assoc,Rat.add_mul,Rat.one_mul,
        Rat.div_mul_cancel (show (2^105 : Rat) ≠ 0 by decide +kernel), ca]
  · have zero := Decidable.not_not.mp nz
    have hz : p.value.abs = 0 := by rw [magnitude_eq,zero,Rat.natCast_ofNat (a := 0),Rat.zero_mul]
    apply exactFloor
    · rw [hz]
      have ha : a=0 := by
        unfold a r unroundedRecord64
        dsimp only
        rw [ite_eq_left zero]
        change (((BitVec.cons false (0#105)).toNat : Nat) : Rat) = 0
        decide +kernel
      rw [ha,Rat.zero_mul]
    · unfold r unroundedRecord64
      dsimp only
      rw [ite_eq_left zero]

/-- **Source:** Russinoff Lemma 16.8, the multiplier's inexact flag.
**Statement:** The finite multiplier loses bits only in a tiny result, whose record
has zero exponent and a clear exponent-overflow flag.
**Proof:** Zero, normal, and exponent-overflow branches all clear sticky.
**Formalization:** A tiny sticky result stays on the fixed $2^{-1127}$ grid. -/
theorem unroundedRecord64_sticky (p : Product64) (hs : (unroundedRecord64 p).sticky = true) :
    (unroundedRecord64 p).exponent = 0 ∧ (unroundedRecord64 p).exponentOverflow = false := by
  unfold unroundedRecord64 at hs ⊢
  dsimp only at hs ⊢
  split at hs
  · contradiction
  · rename_i nz
    rw [ite_eq_right nz]
    split at hs
    · contradiction
    · rename_i high
      rw [ite_eq_right high]
      split at hs
      · rename_i small
        rw [ite_eq_left small]
        exact ⟨rfl,rfl⟩
      · contradiction

end FormalArithmetic.Datapath
