import FormalArithmetic.Datapath.Radix8Output
import FormalArithmetic.ISA.Arm

/-!
# From encoded operands to the divider ports

A tiny divisor and an ordinary divisor can use the same selection table
if their leading ones arrive at the same position. Section 18.2 counts
leading zeros in a subnormal significand, shifts the
leading one into a fixed position, and compensates in the exponent. The
same alignment handles all three precisions. Here the leading one is
placed at bit 63 in an intermediate word. The high bit guarantees that
the normalized divisor is in $[1/2,1)$. A comparison of aligned
significands selects whether the dividend needs one further factor of
two. The quotient significand then lies in $[1,2)$.

For half-precision operands $3/2$ and $5/4$, the intermediate leading
ones already line up. The dividend does not shift again, so the kernel
sees $x=3/4$ and $d=5/8$ and returns $6/5$ before rounding. Reversing
the operands increases the normalized dividend by two and decreases the
quotient exponent by one.
-/

namespace FormalArithmetic.Datapath.Radix8
open FormalArithmetic.Float
open FormalArithmetic.ISA.Arm

/-- **Source:** Russinoff §§18.1–18.2, finite operand decomposition.
**Definition:** A finite signed operand with an integer coefficient and a binary weight.
**Rationale:** Subnormal and normal operands differ in their leading bit and initial weight.
**Formalization:** The common 53-bit significand storage fits all three IEEE formats. -/
structure DivisionOperand where
  negative : Bool
  raw : BitVec 53
  weight : Int
deriving DecidableEq, Repr

/-- **Source:** Russinoff §18.2 and Chapter 5 finite value definitions.
**Definition:** Decode a signed integer coefficient at its binary weight.
**Rationale:** A nonzero normalized operand has this same value after alignment.
**Formalization:** A signed-zero encoding retains its sign separately from the rational. -/
def DivisionOperand.value (a : DivisionOperand) : Rat :=
  let mag := (a.raw.toNat : Rat)*binaryScale a.weight
  if a.negative then -mag else mag

/-- **Source:** Russinoff §18.2, Lemma 18.2.
**Definition:** Restore the leading bit on normals and use the fixed least-bit weight on subnormals.
**Rationale:** The finite part of the divider needs the coefficient and exponent separately.
**Formalization:** NaNs and infinities are handled by the instruction policy. -/
def decodeOperand (p : Precision) (bits : BitVec p.format.width) : Option DivisionOperand :=
  let f := p.format
  let fields := unpackFields bits
  match classify fields with
  | .zero => some ⟨fields.negative,0,0⟩
  | .normal => some ⟨fields.negative,BitVec.ofNat 53 (2^(f.precision-1)+fields.significand.toNat),
      (fields.exponent.toNat : Int)-f.bias+1-f.precision⟩
  | .pseudoDenormal | .denormal => some ⟨fields.negative, fields.significand.setWidth 53,2-(f.precision : Int)-f.bias⟩
  | _ => none

private theorem fracBound (p : Precision) (w : BitVec p.format.width) :
    (unpackFields w).significand.toNat < 2^(p.format.precision-1) := by
  have h := (unpackFields (f := p.format) w).significand.isLt
  cases p <;> exact h

private theorem rawWidth (p : Precision) : 2^(p.format.precision-1) ≤ 2^52 := by
  cases p <;> decide

/-- **Source:** Russinoff §18.2, Lemma 18.2 and Chapter 5 decoding.
**Statement:** The coefficient path decodes every finite input exactly with its stored sign.
**Proof:** Inspect the encoding classification and prove that the restored leading bit fits 53 bits.
**Formalization:** The optional interfaces also agree when an operand requires an exception result. -/
theorem decodeOperand_correct (p : Precision) (bits : BitVec p.format.width) :
    decodeFinite (unpackFields bits) = (decodeOperand p bits).map (fun a => (a.negative,a.value)) := by
  have frac := fracBound p bits
  have width := rawWidth p
  let fields := unpackFields (f := p.format) bits
  have fit : 2^(p.format.precision-1)+fields.significand.toNat < 2^53 := by dsimp [fields]; omega
  have ffit : fields.significand.toNat < 2^53 := by dsimp [fields]; omega
  have mant : (fields.significand.setWidth (p.format.precision-1)).toNat = fields.significand.toNat := by
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt frac]
  cases hc : classify (unpackFields (f := p.format) bits) <;> simp only [decodeFinite, decodeOperand, hc,
    Option.map_some, Option.map_none] <;> try rfl
  case zero =>
    change some (_,0) = some (_,if fields.negative then -((0 : Rat)*binaryScale 0) else 0*binaryScale 0)
    cases fields.negative <;> simp
  case normal =>
    change some (_, if fields.negative then -(_*_) else _*_) = some (_, if fields.negative then -(_*_) else _*_)
    change some (_, if fields.negative then -(((2^(p.format.precision-1)+
      (fields.significand.setWidth (p.format.precision-1)).toNat : Nat) : Rat)*_)
      else (((2^(p.format.precision-1)+(fields.significand.setWidth (p.format.precision-1)).toNat : Nat) : Rat)*_)) = _
    rw [mant,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
    rfl
  case denormal =>
    change some (_, if fields.negative then -(_*_) else _*_) = some (_, if fields.negative then -(_*_) else _*_)
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt ffit]
    rfl
  case pseudoDenormal =>
    change some (_, if fields.negative then -(_*_) else _*_) = some (_, if fields.negative then -(_*_) else _*_)
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt ffit]
    rfl

/-- **Source:** Russinoff §§5.1 and 18.2, significand extraction.
**Statement:** Every decoded finite coefficient fits the significand precision of its actual operand format.
**Proof:** The stored fraction fits one fewer bit than the precision; only a normal restores a leading one.
**Formalization:** The bound also handles the zero coefficient and unnormalized subnormal significands. -/
theorem operand_coefficient_bound (p : Precision) (bits : BitVec p.format.width) (a : DivisionOperand)
    (h : decodeOperand p bits=some a) : a.raw.toNat < 2^p.format.precision := by
  let f := p.format
  let fields := unpackFields (f:=f) bits
  have hf : fields.significand.toNat < 2^(f.precision-1) := fracBound p bits
  have hp : 2^f.precision = 2^(f.precision-1)*2 := by cases p <;> decide
  have fit : 2^(f.precision-1)+fields.significand.toNat < 2^53 := by have hw : 2^(f.precision-1) ≤ 2^52 := rawWidth p; omega
  have ffit : fields.significand.toNat < 2^53 := by omega
  cases hc : classify fields <;> simp only [decodeOperand,show unpackFields (f:=p.format) bits=fields from rfl,
    hc,Option.some.injEq] at h <;> try contradiction
  all_goals subst a
  case zero => exact Nat.two_pow_pos _
  case normal =>
    change (BitVec.ofNat 53 (2^(f.precision-1)+fields.significand.toNat)).toNat < 2^f.precision
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,hp]; omega
  case denormal =>
    change (fields.significand.setWidth 53).toNat < 2^f.precision
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt ffit,hp]; omega
  case pseudoDenormal =>
    change (fields.significand.setWidth 53).toNat < 2^f.precision
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt ffit,hp]; omega

private def aligned (m : BitVec 53) : Nat := m.toNat * 2^(63-m.toNat.log2)

private theorem aligned_range (m : BitVec 53) (ne : m.toNat ≠ 0) :
    2^63 ≤ aligned m ∧ aligned m < 2^64 := by
  have e : m.toNat.log2 < 53 := (Nat.log2_lt ne).mpr m.isLt
  have ⟨lo,hi⟩ := (Nat.log2_eq_iff ne).mp (Eq.refl _)
  have ll := Nat.mul_le_mul_right (2^(63-m.toNat.log2)) lo
  have hh := Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos (63-m.toNat.log2))
  rw [← Nat.pow_add, show m.toNat.log2+(63-m.toNat.log2)=63 by omega] at ll
  rw [← Nat.pow_add, show (m.toNat.log2+1)+(63-m.toNat.log2)=64 by omega] at hh
  exact ⟨ll,hh⟩

/-- **Source:** Russinoff §18.2, Eqs. (18.1)–(18.2).
**Definition:** The normalized fixed-point input and divisor, and the power of two that rescales the normalized quotient.
**Rationale:** The divisor lies in the interval starting at one half; the quotient significand lies between one and two.
**Formalization:** The input port represents the pre-update residual $x/8$ with 67 fractional bits. -/
structure DivisionPorts where
  input : BitVec 71
  divisor : BitVec 71
  exponent : Int
deriving DecidableEq, Repr

/-- **Source:** Russinoff §18.2, normalization and initial exponent difference.
**Definition:** Align the two significand coefficients by their highest ones and choose the normalized dividend and exponent.
**Rationale:** Doubling the smaller aligned dividend moves the quotient into the target binade.
**Formalization:** Exponent weights retain subnormal input shifts. -/
def normalizePorts (a b : DivisionOperand) : DivisionPorts :=
  let u := aligned a.raw
  let v := aligned b.raw
  let small := decide (u<v)
  ⟨BitVec.ofNat 71 (if small then 2*u else u), BitVec.ofNat 71 (8*v),
   a.weight+a.raw.toNat.log2-(b.weight+b.raw.toNat.log2)-(if small then 1 else 0)⟩

/-- **Source:** Russinoff Lemma 18.5(a), Fig. 10.3.
**Definition:** Extract bits 65 through 60 of the normalized divisor as the table address.
**Rationale:** The low six bits of the scaled divisor's leading seven bits select one of 64 bins.
**Formalization:** A 6-bit slice gives a bounded finite index. -/
def portBin (divisor : BitVec 71) : Fin 64 :=
  ⟨(divisor.extractLsb' 60 6).toNat,(divisor.extractLsb' 60 6).isLt⟩

/-- **Source:** Russinoff §18.2, finite operand after sign extraction.
**Definition:** Unsigned magnitude of the restored coefficient at its binary weight.
**Rationale:** Digit selection and precision normalization operate on positive magnitudes.
**Formalization:** An independent sign bit is retained in the operand. -/
def DivisionOperand.magnitude (a : DivisionOperand) : Rat := (a.raw.toNat : Rat)*binaryScale a.weight

private theorem align_scale (a : DivisionOperand) (ne : a.raw.toNat ≠ 0) :
    ((aligned a.raw : Nat) : Rat)*binaryScale (a.weight+a.raw.toNat.log2-63) = a.magnitude := by
  have e := (Nat.log2_lt ne).mpr a.raw.isLt
  have eqn : ((63-a.raw.toNat.log2 : Nat) : Int)+(a.weight+a.raw.toNat.log2-63) = a.weight := by omega
  have scaleEq : (((2^(63-a.raw.toNat.log2) : Nat) : Rat)) = binaryScale (63-a.raw.toNat.log2 : Nat) := by
    simp [binaryScale,Rat.zpow_natCast]
  rw [aligned,Rat.natCast_mul,scaleEq,Rat.mul_assoc,← binaryScale_add,eqn]
  rfl

/-- **Source:** Russinoff §18.2, Lemmas 18.2–18.4.
**Statement:** Normalization meets the divider's exact fixed-point port and interval contracts, and its proposed exponent reconstructs the ratio of the operand magnitudes.
**Proof:** Bound the leading-one shifts, then distribute their powers of two between each aligned coefficient and the corresponding exponent.
**Formalization:** The final equality uses nonzero magnitudes and applies to both normal and subnormal inputs. -/
theorem normalizePorts_correct (a b : DivisionOperand)
    (an : a.raw.toNat ≠ 0) (bn : b.raw.toNat ≠ 0) :
    let ports := normalizePorts a b
    let x : Rat := 8*(ports.input.toNat : Rat)/2^67
    let d : Rat := (ports.divisor.toNat : Rat)/2^67
    1/2 ≤ d ∧ d<1 ∧ d≤x ∧ x<2*d ∧
      (x/d)*binaryScale ports.exponent = a.magnitude / b.magnitude := by
  let u := aligned a.raw
  let v := aligned b.raw
  have ⟨ul,uh⟩ := aligned_range a.raw an
  have ⟨vl,vh⟩ := aligned_range b.raw bn
  change 2^63 ≤ u at ul; change u < 2^64 at uh
  change 2^63 ≤ v at vl; change v < 2^64 at vh
  have sca := align_scale a an
  have scb := align_scale b bn
  change (u : Rat)*binaryScale (a.weight+a.raw.toNat.log2-63) = a.magnitude at sca
  change (v : Rat)*binaryScale (b.weight+b.raw.toNat.log2-63) = b.magnitude at scb
  have vr : 0 < (v : Rat) := Rat.natCast_pos.mpr (by omega)
  have bpos : 0 < b.magnitude := by rw [←scb]; exact Rat.mul_pos vr (binaryScale_pos _)
  have magcancel := Rat.div_mul_cancel (a := a.magnitude) (b := b.magnitude) (by grind)
  let E := a.weight+a.raw.toNat.log2-(b.weight+b.raw.toNat.log2)
  let be := b.weight+b.raw.toNat.log2-63
  let ae := a.weight+a.raw.toNat.log2-63
  have plus : E+be=ae := by dsimp [E,be,ae]; omega
  have less : E-1+be+1=ae := by omega
  have scale0 := binaryScale_add E be
  have scale1 := binaryScale_add (E-1) be
  have scale2 := binaryScale_add (E-1+be) 1
  rw [plus] at scale0
  rw [less] at scale2
  have two : binaryScale 1=2 := by decide +kernel
  rw [two,scale1] at scale2
  change (u : Rat)*binaryScale ae = a.magnitude at sca
  change (v : Rat)*binaryScale be = b.magnitude at scb
  have smallU : u<2^71 := by omega
  have twoU : 2*u<2^71 := by omega
  have eightV : 8*v<2^71 := by omega
  have ul' : (2^63 : Rat) ≤ (u : Rat) := by exact_mod_cast ul
  have vl' : (2^63 : Rat) ≤ (v : Rat) := by exact_mod_cast vl
  have uh' : (u : Rat) < (2^64 : Rat) := by exact_mod_cast uh
  have vh' : (v : Rat) < (2^64 : Rat) := by exact_mod_cast vh
  by_cases lt : u<v
  · have comp : (u : Rat)<v := Rat.natCast_lt_natCast.mpr lt
    change _ ∧ _ ∧ _ ∧ _ ∧ _
    simp only [normalizePorts, show aligned a.raw=u from rfl, show aligned b.raw=v from rfl,
      lt,decide_true,ite_true,BitVec.toNat_ofNat,Nat.mod_eq_of_lt twoU,Nat.mod_eq_of_lt eightV,
      Rat.natCast_mul,Rat.natCast_ofNat]
    have hp : (0 : Rat)<8*v/2^67 := by grind
    have can := Rat.div_mul_cancel (a := 8*(2*u)/2^67) (b := 8*(v : Rat)/2^67) (by grind)
    change _ ∧ _ ∧ _ ∧ _ ∧ _*binaryScale (E-1)=_
    grind
  · have comp : (v : Rat)≤u := Rat.natCast_le_natCast.mpr (by omega)
    change _ ∧ _ ∧ _ ∧ _ ∧ _
    simp only [normalizePorts, show aligned a.raw=u from rfl, show aligned b.raw=v from rfl,
      lt,decide_false,ite_false,Bool.false_eq_true,BitVec.toNat_ofNat,Nat.mod_eq_of_lt smallU,Nat.mod_eq_of_lt eightV,
      Rat.natCast_mul,Rat.natCast_ofNat,Int.sub_zero]
    have hp : (0 : Rat)<8*v/2^67 := by grind
    have can := Rat.div_mul_cancel (a := 8*(u : Rat)/2^67) (b := 8*(v : Rat)/2^67) (by grind)
    change _ ∧ _ ∧ _ ∧ _ ∧ _*binaryScale E=_
    grind

/-- **Source:** Russinoff §18.2, Lemma 18.5.
**Statement:** The six-bit divisor slice selects the correct mathematical threshold row for the normalized fixed-point port.
**Proof:** The truncated high word is the floor of the normalized quantity in bin units, up to the fixed offset 64. Taking the low six bits removes that offset.
**Formalization:** The port's binary point is after its low 67 bits. -/
theorem portBin_correct (word : BitVec 71) (d : Rat) (dl : 1/2≤d) (dh : d<1)
    (rep : d=(word.toNat : Rat)/2^67) : portBin word = SRT.div8Bin d := by
  let n := word.toNat
  let q := n/2^60
  have loN := Nat.div_mul_le_self n (2^60)
  have hiN : n < (q+1)*2^60 := (Nat.div_lt_iff_lt_mul (by decide : 0<2^60)).mp (by omega)
  have loR : (q : Rat)*2^60 ≤ n := by exact_mod_cast loN
  have hiR : (n : Rat) < ((q : Rat)+1)*2^60 := by exact_mod_cast hiN
  change d=(n : Rat)/2^67 at rep
  have bound : 64≤q ∧ q<128 := by
    have lr : (63 : Rat) < q := by grind
    have hr : (q : Rat)<128 := by grind
    have low : 63<q := by exact_mod_cast lr
    exact ⟨by omega, by exact_mod_cast hr⟩
  have idx : (128*(d-1/2)).floor = (q : Int)-64 := by
    apply Int.le_antisymm
    · apply Int.le_of_lt_add_one; apply Rat.floor_lt_iff.mpr
      simp only [Rat.intCast_sub,Rat.intCast_add,Rat.intCast_ofNat,Rat.intCast_natCast]; grind
    · apply Rat.le_floor_iff.mpr
      simp only [Rat.intCast_sub,Rat.intCast_ofNat,Rat.intCast_natCast]; grind
  apply Fin.ext
  change (word.extractLsb' 60 6).toNat = ((128*(d-1/2)).floor).toNat%64
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,idx]
  change q%64 = ((q : Int)-64).toNat%64
  omega

end FormalArithmetic.Datapath.Radix8
