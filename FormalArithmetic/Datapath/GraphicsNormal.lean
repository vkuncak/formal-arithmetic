import FormalArithmetic.Datapath.GraphicsInput
import FormalArithmetic.Datapath.GraphicsGrid
import FormalArithmetic.Datapath.GraphicsSaturation
import FormalArithmetic.Datapath.GraphicsFarSubtract

/-!
# Prepared graphics addition from normal input words

Consider the two inputs to the *adder* in a fused operation. One is
an exact product of two significands and the other comes straight from
the third operand. Even when all three binary32 inputs are normal,
these two terms can add, nearly cancel, or cancel exactly. The circuit
therefore has to align both onto the same grid before it can choose a
sign or a rounding bit. The 48-bit product begins at bit 46 or 47 and
the expanded addend at bit 47. Align the term with the smaller biased
exponent. When magnitudes add, the leading one is at bit 48 or above
on the alignment grid, requiring at most 28 left shifts.

With opposite signs, an exponent gap of zero or one can cancel almost
all leading bits. The two appended zeros make those two alignment
shifts exact. The complement and carry select the sign of the actual
difference, and the all-propagate flag detects exact zero. With a wider
gap, the coefficient bounds guarantee a retained magnitude of at least
$2^{24}$ on the alignment grid. This leaves enough bits for the
normalizer to preserve the guard and sticky interpretation.

The scale controller sees the original encoded words. A normal addend
bypasses the subnormal lift. For every triple of normal input words,
`graphicsNormalWords_correct` follows this alignment, subtraction,
normalization and packing circuitry all the way to the output word,
which can itself be subnormal. For the wider domain of finite input
words, including subnormals and signed zeros, the exact-reference
model has its own correctness and totality proofs,
`graphicsFMAWords_scale_correct` and `graphicsFMAWords_total`.

## Read two cancellations by their words

In the first example, $1\cdot1-1$ cancels exactly. Rounding toward
negative infinity selects negative zero, encoded as `0x80000000`.
In the second, the addend is the next binary32 value below $-1$.
The aligned result is $-2^{-23}$, encoded as `0xb4000000`.

```lean
import FormalArithmetic.Datapath.GraphicsNormal
open FormalArithmetic.Datapath

#eval graphicsNormalWords 1 false 0x3f800000 0x3f800000 0xbf800000 0
#eval graphicsNormalWords 3 false 0x3f800000 0x3f800000 0xbf800001 0
```
-/

set_option autoImplicit false

namespace FormalArithmetic.Datapath

open FormalArithmetic.Float

private def normalCoeff (f : Fields singleFormat) : BitVec 24 :=
  BitVec.ofNat 24 (f.significand.toNat + 2^23)

private theorem normalCoeff_value (f : Fields singleFormat) :
    (normalCoeff f).toNat = f.significand.toNat + 2^23 := by
  have bound := f.significand.isLt
  change f.significand.toNat < 2^23 at bound
  rw [normalCoeff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem normalDecode_agrees (f : Fields singleFormat) (normal : classify f = .normal) :
    decodeFinite f = some (f.negative,
      (graphicsOperand (normalCoeff f) f.negative ((f.exponent.toNat : Int) - 150)).value) := by
  rw [decodeGraphicsInput_agrees f, decodeGraphicsInput, normal]
  rfl

private def expanded (f : Fields singleFormat) : BitVec 48 :=
  normalCoeff f ++ 0#24

private theorem expanded_value (f : Fields singleFormat) :
    (expanded f).toNat = (normalCoeff f).toNat * 2^24 := by
  rw [expanded, BitVec.toNat_append_eq_mul_add, BitVec.toNat_zero, Nat.add_zero]

private def productExp (a b : Fields singleFormat) : Int :=
  (a.exponent.toNat : Int) + (b.exponent.toNat : Int) + 2

private def addendExp (c : Fields singleFormat) : Int :=
  (c.exponent.toNat : Int) + 128

/-- **Source:** Russinoff, §§22.2 and 22.4, Lemmas 22.1 and 22.6–22.7.
**Definition:** The two 48-bit coefficients ordered by biased exponent and
the sign common to the product and addend.
**Rationale:** Ordering by exponent identifies the operand requiring right alignment.
**Formalization:** The same-sign normal-input path builds the hidden bits before multiplication. -/
structure GraphicsNormalOperands where
  /-- The coefficient selected by the larger exponent. -/
  large : BitVec 48
  /-- The other coefficient. -/
  small : BitVec 48
  /-- The larger of the product and expanded-addend exponents. -/
  largeExponent : Int
  /-- The other exponent. -/
  smallExponent : Int
  /-- The sign of the operand selected by the exponent comparison. -/
  negative : Bool
  deriving Repr

/-- **Source:** Russinoff, §§22.2 and 22.4, the normal cases of `fmul32` and `fadd32`.
**Definition:** Multiply the two restored normal significands, widen the addend,
and order the two terms by their source biased exponents.
**Rationale:** Tie the exponent of the expanded addend to the unnormalized product's bias.
**Formalization:** Equal exponents select the expanded addend, as in the companion. -/
def graphicsNormalOperands (a b c : Fields singleFormat) : GraphicsNormalOperands :=
  let p := product24 (normalCoeff a) (normalCoeff b)
  let pe := productExp a b
  let ce := addendExp c
  let neg := a.negative ^^ b.negative
  if pe ≤ ce then ⟨expanded c, p, ce, pe, c.negative⟩ else ⟨p, expanded c, pe, ce, neg⟩

/-- **Source:** Russinoff, §22.4, ordering before Lemma 22.8.
**Statement:** The normal preparation orders the exponents and both coefficients
are at least $2^{46}$.
**Proof:** Each restored significand includes the hidden bit. Multiply the
two significand bounds for the product and use the 24-position expansion
for the addend.
**Formalization:** Either exponent-order branch preserves these bounds. -/
theorem graphicsNormalOperands_bounds (a b c : Fields singleFormat) :
    let op := graphicsNormalOperands a b c
    op.smallExponent ≤ op.largeExponent ∧ 2^46 ≤ op.large.toNat ∧ 2^46 ≤ op.small.toNat := by
  have loA : 2^23 ≤ (normalCoeff a).toNat := by rw [normalCoeff_value]; omega
  have loB : 2^23 ≤ (normalCoeff b).toNat := by rw [normalCoeff_value]; omega
  have loC : 2^23 ≤ (normalCoeff c).toNat := by rw [normalCoeff_value]; omega
  have productLo : 2^46 ≤ (product24 (normalCoeff a) (normalCoeff b)).toNat := by
    rw [product24_correct]
    have h : 2^23 * 2^23 ≤ (normalCoeff a).toNat * (normalCoeff b).toNat := Nat.mul_le_mul loA loB
    exact h
  have addendLo : 2^46 ≤ (expanded c).toNat := by
    rw [expanded_value]
    exact Nat.le_trans (by decide : 2^46 ≤ 2^23 * 2^24) (Nat.mul_le_mul_right _ loC)
  by_cases h : productExp a b ≤ addendExp c
  · simpa only [graphicsNormalOperands, h, ite_true] using And.intro h (And.intro addendLo productLo)
  · simpa only [graphicsNormalOperands, h, ite_false] using
      And.intro (Int.le_of_lt (Int.not_le.mp h)) (And.intro productLo addendLo)

/-- **Source:** Russinoff, §22.2 and §22.4, significand width and expanded addend.
**Statement:** Neither prepared coefficient exceeds $2^{48}-2^{24}$.
**Proof:** Multiply the two largest possible 24-bit coefficients, or expand
a 24-bit coefficient by 24 zero positions.
**Formalization:** The bound holds on either branch of the exponent comparison. -/
theorem graphicsNormalOperands_upper (a b c : Fields singleFormat) :
    let op := graphicsNormalOperands a b c
    op.large.toNat ≤ 2^48 - 2^24 ∧ op.small.toNat ≤ 2^48 - 2^24 := by
  have coeff (f : Fields singleFormat) : (normalCoeff f).toNat ≤ 2^24 - 1 := by
    have := (normalCoeff f).isLt
    omega
  have productHi : (product24 (normalCoeff a) (normalCoeff b)).toNat ≤ 2^48 - 2^24 := by
    rw [product24_correct]
    exact Nat.le_trans (Nat.mul_le_mul (coeff a) (coeff b)) (by decide)
  have addendHi : (expanded c).toNat ≤ 2^48 - 2^24 := by
    rw [expanded_value]
    exact Nat.mul_le_mul_right (2^24) (coeff c)
  by_cases h : productExp a b ≤ addendExp c
  · simpa only [graphicsNormalOperands, h, ite_true] using And.intro addendHi productHi
  · simpa only [graphicsNormalOperands, h, ite_false] using And.intro productHi addendHi

private theorem normalOperand_value (f : Fields singleFormat) :
    (graphicsOperand (normalCoeff f) f.negative ((f.exponent.toNat : Int) - 150)).value =
      let m := ((normalCoeff f).toNat : Rat) * binaryScale ((f.exponent.toNat : Int) - 150)
      if f.negative then -m else m := by
  cases f.negative <;> simp [graphicsOperand, Dyadic.value, Rat.neg_mul] <;> rfl

private theorem normalProduct_value (a b : Fields singleFormat) (scale : Int) :
    ((product24 (normalCoeff a) (normalCoeff b)).toNat : Rat) *
      binaryScale (scale + productExp a b - 302) =
      (((normalCoeff a).toNat : Rat) * binaryScale ((a.exponent.toNat : Int) - 150)) *
      (((normalCoeff b).toNat : Rat) * binaryScale ((b.exponent.toNat : Int) - 150)) *
      binaryScale scale := by
  have splitExp : scale + productExp a b - 302 =
      ((a.exponent.toNat : Int) - 150) + ((b.exponent.toNat : Int) - 150) + scale := by
    unfold productExp
    omega
  rw [product24_correct, Rat.natCast_mul, splitExp, binaryScale_add, binaryScale_add]
  letI : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
  letI : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
  ac_rfl

private theorem normalAddend_value (c : Fields singleFormat) (scale : Int) :
    ((expanded c).toNat : Rat) * binaryScale (scale + addendExp c - 302) =
      ((normalCoeff c).toNat : Rat) * binaryScale ((c.exponent.toNat : Int) - 150) * binaryScale scale := by
  rw [expanded_value, Rat.natCast_mul,
    show (((2^24 : Nat) : Rat)) = binaryScale 24 by decide +kernel,
    Rat.mul_assoc, ← binaryScale_add, Rat.mul_assoc, ← binaryScale_add]
  congr 2
  unfold addendExp
  omega

private theorem graphicsNormalSignedTerms (sp sc : Bool) (p c : Rat) :
    (if sp then -(if sp ^^ sc then p - c else p + c) else (if sp ^^ sc then p - c else p + c)) =
      (if sp then -p else p) + (if sc then -c else c) := by
  cases sp <;> cases sc <;> simp [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]

/-- **Source:** Russinoff §§22.2–22.4, Lemmas 22.1, 22.7 and 22.11–22.12.
**Statement:** The ordered terms denote the exact scaled product and addend
when the sign of the selected term and the subtraction control are applied.
**Proof:** Compare each prepared term with the normal decode and combine the
signed terms in either exponent order.
**Formalization:** The theorem uses the exact values delivered by the
ordinary finite decoder and includes opposite-sign inputs. -/
theorem graphicsNormalOperands_signedValue (a b c : Fields singleFormat) (scale : Int)
    (na : classify a = .normal) (nb : classify b = .normal) (nc : classify c = .normal) :
    let op := graphicsNormalOperands a b c
    let p := (op.large.toNat : Rat) * binaryScale (scale + op.largeExponent - 302)
    let q := (op.small.toNat : Rat) * binaryScale (scale + op.smallExponent - 302)
    let sub := a.negative ^^ b.negative ^^ c.negative
    let v := if op.negative then -(if sub then p - q else p + q) else (if sub then p - q else p + q)
    (do
      let (_, av) ← decodeFinite a
      let (_, bv) ← decodeFinite b
      let (_, cv) ← decodeFinite c
      some ((av * bv + cv) * binaryScale scale)) = some v := by
  rw [normalDecode_agrees a na, normalDecode_agrees b nb, normalDecode_agrees c nc]
  let p := ((product24 (normalCoeff a) (normalCoeff b)).toNat : Rat) *
    binaryScale (scale + productExp a b - 302)
  let q := ((expanded c).toNat : Rat) * binaryScale (scale + addendExp c - 302)
  let sn := a.negative ^^ b.negative
  let cn := c.negative
  have terms :
      (if sn then -p else p) + (if cn then -q else q) =
        ((graphicsOperand (normalCoeff a) a.negative ((a.exponent.toNat : Int) - 150)).value *
          (graphicsOperand (normalCoeff b) b.negative ((b.exponent.toNat : Int) - 150)).value +
          (graphicsOperand (normalCoeff c) c.negative ((c.exponent.toNat : Int) - 150)).value) *
          binaryScale scale := by
    rw [normalOperand_value, normalOperand_value, normalOperand_value]
    dsimp only [p, q, sn, cn]
    rw [normalProduct_value, normalAddend_value]
    have signs (sa sb sc : Bool) (x y z d : Rat) :
        (if sa ^^ sb then -(x*y*d) else x*y*d) + (if sc then -(z*d) else z*d) =
          (((if sa then -x else x) * (if sb then -y else y)) + (if sc then -z else z)) * d := by
      cases sa <;> cases sb <;> cases sc <;>
        simp [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.add_mul]
    exact signs ..
  by_cases h : productExp a b ≤ addendExp c
  · have prepared : graphicsNormalOperands a b c =
        ⟨expanded c, product24 (normalCoeff a) (normalCoeff b), addendExp c, productExp a b, cn⟩ := by
      simp only [graphicsNormalOperands, h, ite_true, cn]
    rw [prepared]
    change _ = some (if cn then -(if sn ^^ cn then q - p else q + p)
      else (if sn ^^ cn then q - p else q + p))
    rw [Bool.xor_comm sn cn, graphicsNormalSignedTerms, Rat.add_comm]
    exact congrArg some terms.symm
  · have prepared : graphicsNormalOperands a b c =
        ⟨product24 (normalCoeff a) (normalCoeff b), expanded c, productExp a b, addendExp c, sn⟩ := by
      simp only [graphicsNormalOperands, h, ite_false, sn]
    rw [prepared]
    change _ = some (if sn then -(if sn ^^ cn then p - q else p + q)
      else (if sn ^^ cn then p - q else p + q))
    rw [graphicsNormalSignedTerms]
    exact congrArg some terms.symm

/-- **Source:** Russinoff §§22.2–22.4, Lemma 22.11, same-sign branch.
**Statement:** In same-sign addition the prepared magnitudes add, and the
common sign applies to their scaled sum.
**Proof:** The subtraction control is the exclusive-or of two equal signs.
**Formalization:** Use the exact same normal operand decoding as the full
signed preparation. -/
theorem graphicsNormalOperands_value (a b c : Fields singleFormat) (scale : Int)
    (na : classify a = .normal) (nb : classify b = .normal) (nc : classify c = .normal)
    (same : (a.negative ^^ b.negative) = c.negative) :
    let op := graphicsNormalOperands a b c
    let p := (op.large.toNat : Rat) * binaryScale (scale + op.largeExponent - 302)
    let q := (op.small.toNat : Rat) * binaryScale (scale + op.smallExponent - 302)
    let v := if op.negative then -(p + q) else p + q
    (do
      let (_, av) ← decodeFinite a
      let (_, bv) ← decodeFinite b
      let (_, cv) ← decodeFinite c
      some ((av * bv + cv) * binaryScale scale)) = some v := by
  simpa only [same, Bool.xor_self, Bool.false_eq_true, ite_false] using
    graphicsNormalOperands_signedValue a b c scale na nb nc

/-- **Source:** Russinoff, §§22.3–22.4, the normal-input portion of the source adder.
**Definition:** Prepare the same-sign normal terms and compute the rebased exponent.
**Rationale:** The normal addend keeps its original coefficient, so its effective
scale and the scale transmitted to the adder agree.
**Formalization:** The signed exponent is preserved for the early tiny-output test. -/
def graphicsNormalWordsPreparation (enabled : Bool) (a b c d : BitVec 32) :
    GraphicsNormalOperands × Int :=
  let af := unpackFields (f := singleFormat) a
  let bf := unpackFields (f := singleFormat) b
  let cf := unpackFields (f := singleFormat) c
  let ops := graphicsNormalOperands af bf cf
  let control := graphicsScaleControl enabled d.toInt af bf cf
  (ops, control.afterLift + ops.largeExponent + 794)

/-- **Source:** Russinoff, §22.4, Lemmas 22.19–22.28, finite normalized output branch.
**Definition:** Execute the finite packing branch of the same-sign normal binary32 path.
**Rationale:** Select ordinary bits from the actual alignment, prediction and rounding
packet when the output remains finite.
**Formalization:** Inputs outside the same-sign normal class, the early tiny bypass,
and results requiring the overflow path return `none`. -/
def graphicsNormalWordsPack (mode : Fin 6) (enabled : Bool) (a b c d : BitVec 32) :
    Option (BitVec 32) :=
  let af := unpackFields (f := singleFormat) a
  let bf := unpackFields (f := singleFormat) b
  let cf := unpackFields (f := singleFormat) c
  let (ops, rebased) := graphicsNormalWordsPreparation enabled a b c d
  let distance := (ops.largeExponent - ops.smallExponent).toNat
  let r := graphicsRoundingMode mode
  if classify af = .normal ∧ classify bf = .normal ∧ classify cf = .normal ∧
      (af.negative ^^ bf.negative) = cf.negative ∧ 896 ≤ rebased then
    let sumExp := rebased.toNat
    let packet := graphicsRoundPacket ops.large ops.small distance sumExp false ops.negative
    let e := graphicsPacketExponent sumExp packet
    let f := packet.halfUnits.toNat / 2 % 2^23
    let i := (graphicsPacketIncrement r packet).toNat
    if e + (f+i) / 2^23 < 255 then some (graphicsPack r sumExp packet) else none
  else none

/-- **Source:** Russinoff, §§22.1–22.4, normal same-sign inputs and finite non-bypass output.
**Statement:** The encoded same-sign normal path returns the structural circuit's word
and agrees with binary32 normal or subnormal rounding of the exact decoded fused expression.
**Proof:** Normal preparation supplies the sign, exponent order and the lower bound
on the aligned magnitude. Those bounds rule out cancellation and establish the
necessary shift bound, allowing alignment, LZA, GRS and packing to compose.
**Formalization:** Signed scale has passed through the source controller.
The normal-word class and the finite result-branch tests are the only assumptions. -/
theorem graphicsNormalWordsPack_correct (mode : Fin 6) (enabled : Bool) (a b c d : BitVec 32) :
    let af := unpackFields (f := singleFormat) a
    let bf := unpackFields (f := singleFormat) b
    let cf := unpackFields (f := singleFormat) c
    let (ops, rebased) := graphicsNormalWordsPreparation enabled a b c d
    let sumExp := rebased.toNat
    let distance := (ops.largeExponent - ops.smallExponent).toNat
    let packet := graphicsRoundPacket ops.large ops.small distance sumExp false ops.negative
    let r := graphicsRoundingMode mode
    let scale := (graphicsScaleControl enabled d.toInt af bf cf).effective
    classify af = .normal → classify bf = .normal → classify cf = .normal →
      (af.negative ^^ bf.negative) = cf.negative → 896 ≤ rebased →
      graphicsPacketExponent sumExp packet +
        (packet.halfUnits.toNat / 2 % 2^23 + (graphicsPacketIncrement r packet).toNat) / 2^23 < 255 →
    graphicsNormalWordsPack mode enabled a b c d = (do
      let (_, av) ← decodeFinite af
      let (_, bv) ← decodeFinite bf
      let (_, cv) ← decodeFinite cf
      let x := (av*bv+cv)*binaryScale scale
      let k := ISA.Arm.minNormalExponent singleFormat
      let v := if x.abs < binaryScale k then roundDenormal r singleFormat.precision k x
        else roundPrecision r singleFormat.precision x
      (encodeFinite singleFormat cf.negative v.value).map packFields) := by
  let af := unpackFields (f := singleFormat) a
  let bf := unpackFields (f := singleFormat) b
  let cf := unpackFields (f := singleFormat) c
  let ops := graphicsNormalOperands af bf cf
  let rebased := (graphicsScaleControl enabled d.toInt af bf cf).afterLift + ops.largeExponent + 794
  let sumExp := rebased.toNat
  let distance := (ops.largeExponent - ops.smallExponent).toNat
  let packet := graphicsRoundPacket ops.large ops.small distance sumExp false ops.negative
  let r := graphicsRoundingMode mode
  let scale := (graphicsScaleControl enabled d.toInt af bf cf).effective
  change classify af = .normal → classify bf = .normal → classify cf = .normal →
    (af.negative ^^ bf.negative) = cf.negative → 896 ≤ rebased →
    (graphicsPacketExponent sumExp packet +
      (packet.halfUnits.toNat / 2 % 2^23 + (graphicsPacketIncrement r packet).toNat) / 2^23 < 255) → _
  intro ha hb hc same high finite
  have hcontrol := graphicsScaleControl_normal_addend enabled d.toInt af bf cf hc
  have hscale : scale = (graphicsScaleControl enabled d.toInt af bf cf).afterLift := by
    simp only [scale, GraphicsScale.effective, hcontrol, Bool.false_eq_true, ite_false, Int.add_zero]
  have rebase : (sumExp : Int) = scale + ops.largeExponent + 794 := by
    change (rebased.toNat : Int) = _
    rw [Int.toNat_of_nonneg (by omega)]
    simp only [hscale, rebased]
  have inRange : 896 ≤ sumExp := by omega
  have ⟨order, largeNormal, _⟩ := graphicsNormalOperands_bounds af bf cf
  have ⟨severe, nonzero, packetSign, shift⟩ := graphicsRoundPacket_normalAdd_bounds
    ops.large ops.small distance sumExp ops.negative inRange largeNormal
  have packed := graphicsPrepared_pack r ops.large ops.small ops.largeExponent ops.smallExponent scale
    false ops.negative sumExp order rebase inRange severe nonzero
    (fun hs => False.elim (Bool.false_ne_true hs)) (fun _ => Nat.le_trans shift (by decide)) finite
  have val := graphicsNormalOperands_value af bf cf scale ha hb hc same
  have sign : ops.negative = cf.negative := by
    change (graphicsNormalOperands af bf cf).negative = cf.negative
    by_cases h : productExp af bf ≤ addendExp cf <;> simp [graphicsNormalOperands, h, same]
  have opened : graphicsNormalWordsPack mode enabled a b c d = some (graphicsPack r sumExp packet) := by
    simp only [graphicsNormalWordsPack, graphicsNormalWordsPreparation]
    change (if classify af = .normal ∧ classify bf = .normal ∧ classify cf = .normal ∧
        (af.negative ^^ bf.negative) = cf.negative ∧ 896 ≤ rebased then
      if graphicsPacketExponent sumExp packet +
          (packet.halfUnits.toNat / 2 % 2^23 + (graphicsPacketIncrement r packet).toNat) / 2^23 < 255
      then some (graphicsPack r sumExp packet) else none else none) = _
    rw [ite_eq_left ⟨ha, hb, hc, same, high⟩, ite_eq_left finite]
  rw [opened, packed]
  change (encodeFinite singleFormat packet.negative _).map packFields = _
  rw [show packet.negative = cf.negative from packetSign.trans sign]
  rw [normalDecode_agrees af ha, normalDecode_agrees bf hb, normalDecode_agrees cf hc] at val ⊢
  let ap := (ops.large.toNat : Rat) * binaryScale (scale + ops.largeExponent - 302)
  let bp := (ops.small.toNat : Rat) * binaryScale (scale + ops.smallExponent - 302)
  let v := if ops.negative then -(ap + bp) else ap + bp
  let av := (graphicsOperand (normalCoeff af) af.negative ((af.exponent.toNat : Int) - 150)).value
  let bv := (graphicsOperand (normalCoeff bf) bf.negative ((bf.exponent.toNat : Int) - 150)).value
  let cv := (graphicsOperand (normalCoeff cf) cf.negative ((cf.exponent.toNat : Int) - 150)).value
  let u := (av*bv+cv)*binaryScale scale
  let grid := binaryScale ((sumExp : Int) - 1045 - packet.shift)
  let k := ISA.Arm.minNormalExponent singleFormat
  have keep : _ := fun (_ : (graphicsAlignedAddends ops.large ops.small distance false).2.2 = true) =>
    Nat.le_trans shift (by decide : 28 ≤ 52)
  have window := (graphicsPrepared_result r ops.large ops.small ops.largeExponent ops.smallExponent
    scale false ops.negative sumExp order rebase inRange severe nonzero (fun hs => False.elim (Bool.false_ne_true hs)) keep).2
  change (packet.halfUnits.toNat : Rat) * binaryScale ((sumExp : Int)-1046-packet.shift) ≤ v.abs ∧
    v.abs < ((packet.halfUnits.toNat : Rat)+1)*binaryScale ((sumExp : Int)-1046-packet.shift) at window
  obtain ⟨expBound, clamp⟩ := graphicsRoundPacket_exponentClamp ops.large ops.small distance sumExp
    false ops.negative inRange severe nonzero (fun hs => False.elim (Bool.false_ne_true hs))
  have correct := graphicsPacketGrid_correct r sumExp packet v window expBound clamp
  change some u = some v at val
  change (encodeFinite singleFormat cf.negative (roundGrid r grid v).value).map packFields =
    (encodeFinite singleFormat cf.negative
      (if u.abs < binaryScale k then roundDenormal r singleFormat.precision k u
        else roundPrecision r singleFormat.precision u).value).map packFields
  rw [correct, Option.some.inj val]

/-!
## Early tiny output

When the signed rebased exponent is below 896, neither the aligned
mantissa nor the leading-zero predictor is needed to choose the word.
The exact sum has magnitude below half a subnormal unit. Pack sign
with zero exponent and fraction, and apply the directed or odd
rounding increment to the low bit.
-/

/-- **Source:** Russinoff, §22.4 and Theorem 22.1(c), early tiny output.
**Definition:** Pack sign, zero exponent and fraction, followed by the tiny increment.
**Rationale:** A nonzero result below half a subnormal unit has no retained bits
and no guard bit. Its sticky bit is set.
**Formalization:** Modes that increment produce one unit of the subnormal grid. -/
def graphicsTinyWord (mode : RoundingMode) (sign : Bool) : BitVec 32 :=
  BitVec.ofNat 32 (sign.toNat * 2^31 + (roundIncrement mode sign false false true).toNat)

private theorem graphicsTinyWord_agrees (mode : RoundingMode) (sign : Bool) :
    graphicsTinyResult mode sign = some (graphicsTinyWord mode sign) := by
  unfold graphicsTinyResult graphicsTinyWord
  generalize roundIncrement mode sign false false true = inc
  cases sign <;> cases inc <;> decide +kernel

private theorem graphicsPositiveSigned (negative : Bool) (m : Rat) (positive : 0 < m) :
    let x := if negative then -m else m
    x ≠ 0 ∧ decide (x < 0) = negative ∧ x.abs = m := by
  have neg : -m < 0 := by
    simpa only [Rat.neg_zero] using Rat.neg_lt_neg positive
  cases negative
  · exact ⟨Rat.ne_of_gt positive, decide_eq_false (Rat.not_lt.mpr (Rat.le_of_lt positive)),
      Rat.abs_of_nonneg (Rat.le_of_lt positive)⟩
  · exact ⟨Rat.ne_of_lt neg, decide_eq_true neg,
      Rat.abs_neg.trans (Rat.abs_of_nonneg (Rat.le_of_lt positive))⟩

private theorem graphicsPrepared_positive (large small : BitVec 48)
    (largeExponent smallExponent scale : Int) (sub : Bool) (largeNz : large.toNat ≠ 0)
    (far : sub = true → smallExponent + 2 ≤ largeExponent ∧ 2^46 ≤ large.toNat) :
    let p := (large.toNat : Rat) * binaryScale (scale + largeExponent - 302)
    let q := (small.toNat : Rat) * binaryScale (scale + smallExponent - 302)
    0 < (if sub then p - q else p + q) := by
  intro p q
  have pPos : 0 < p :=
    Rat.mul_pos (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero largeNz)) (binaryScale_pos _)
  have qNonneg : 0 ≤ q := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (binaryScale_pos _))
  cases hs : sub
  · change (0 : Rat) < p+q
    exact Std.lt_of_lt_of_le pPos (by simpa only [Rat.add_zero] using
      (Rat.add_le_add_left (c := p)).mpr qNonneg)
  · obtain ⟨gap, enough⟩ := far hs
    have pu : binaryScale (scale + largeExponent - 302 + 46) ≤ p := by
      rw [Int.add_comm _ (46 : Int), binaryScale_add,
        show binaryScale 46 = ((2^46 : Nat) : Rat) by decide +kernel]
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr enough)
        (Rat.le_of_lt (binaryScale_pos _))
    have qv : q < binaryScale (scale + smallExponent - 302 + 48) := by
      rw [Int.add_comm _ (48 : Int), binaryScale_add,
        show binaryScale 48 = ((2^48 : Nat) : Rat) by decide +kernel]
      exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr small.isLt) (binaryScale_pos _)
    have lt : q < p := Std.lt_of_lt_of_le qv (Rat.le_trans (binaryScale_le _ _ (by omega)) pu)
    change (0 : Rat) < p - q
    apply (Rat.lt_iff_sub_pos _ _).mp
    exact lt

/-- **Source:** Russinoff, §22.4, Lemma 22.18, the early exponent cutoff.
**Statement:** A prepared sum below the exponent cutoff has magnitude below half
a subnormal unit, in either operand order and regardless of the selected sign.
**Proof:** The sum of both unsigned terms is smaller than twice the larger
coefficient bound at the selected exponent. Any signed difference is bounded
by that same sum.
**Formalization:** The cutoff is stated on the signed rebased exponent. -/
theorem graphicsPrepared_tinyMagnitude (large small : BitVec 48)
    (largeExponent smallExponent scale : Int) (sub negative : Bool)
    (ordered : smallExponent ≤ largeExponent) (early : scale + largeExponent + 794 < 896) :
    let p := (large.toNat : Rat) * binaryScale (scale + largeExponent - 302)
    let q := (small.toNat : Rat) * binaryScale (scale + smallExponent - 302)
    let m := if sub then p - q else p + q
    let sum := if negative then -m else m
    sum.abs < binaryScale (-150) := by
  intro p q m sum
  let u := scale + largeExponent - 302
  let v := scale + smallExponent - 302
  have lmax : p < binaryScale (u+48) := by
    change (large.toNat : Rat) * binaryScale u < _
    rw [Int.add_comm u, binaryScale_add, show binaryScale 48 = ((2^48 : Nat) : Rat) by decide +kernel]
    exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr large.isLt) (binaryScale_pos _)
  have smax : q < binaryScale (u+48) := by
    have qlt : q < binaryScale (v+48) := by
      change (small.toNat : Rat) * binaryScale v < _
      rw [Int.add_comm v, binaryScale_add, show binaryScale 48 = ((2^48 : Nat) : Rat) by decide +kernel]
      exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr small.isLt) (binaryScale_pos _)
    exact Std.lt_of_lt_of_le qlt (binaryScale_le _ _ (by dsimp [u, v]; omega))
  have total : p + q < binaryScale (u + 48) + binaryScale (u + 48) :=
    Std.lt_trans (Rat.add_lt_add_right.mpr lmax) (Rat.add_lt_add_left.mpr smax)
  have twice : binaryScale (u + 48) + binaryScale (u + 48) = binaryScale (u + 48 + 1) := by
    rw [binaryScale_add (u+48), show binaryScale 1 = (1 : Rat) + 1 by decide +kernel,
      Rat.mul_add, Rat.mul_one]
  have pnn : 0 ≤ p := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (binaryScale_pos _))
  have qnn : 0 ≤ q := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (binaryScale_pos _))
  have unsigned : sum.abs = m.abs := by
    change (if negative then -m else m).abs = m.abs
    cases negative <;> simp
  have bound : m.abs ≤ p + q := by
    change (if sub then p-q else p+q).abs ≤ _
    cases sub
    · rw [ite_eq_right Bool.false_ne_true, Rat.abs_of_nonneg (by grind)]
      exact Rat.le_refl
    · rw [ite_eq_left rfl]
      have boundOne (a b : Rat) (hb : 0 ≤ b) : a-b ≤ a+b := by
        rw [Rat.sub_eq_add_neg]
        have opp : -b ≤ 0 := by simpa only [Rat.neg_zero] using Rat.neg_le_neg hb
        exact (Rat.add_le_add_left (c := a)).mpr (Rat.le_trans opp hb)
      by_cases h : 0 ≤ p-q
      · rw [Rat.abs_of_nonneg h]
        exact boundOne p q qnn
      · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp h)), Rat.neg_sub, Rat.add_comm]
        exact boundOne q p pnn
  rw [unsigned]
  rw [twice] at total
  have reach : u + 48 + 1 ≤ -150 := by
    change scale + largeExponent - 302 + 48 + 1 ≤ -150
    omega
  exact Std.lt_of_le_of_lt bound (Std.lt_of_lt_of_le total (binaryScale_le _ _ reach))

private theorem graphicsFMAWords_effective (mode : Fin 6) (enabled : Bool) (a b c d : BitVec 32) :
    let af := unpackFields (f := singleFormat) a
    let bf := unpackFields (f := singleFormat) b
    let cf := unpackFields (f := singleFormat) c
    let scale := (graphicsScaleControl enabled d.toInt af bf cf).effective
    graphicsFMAWords mode enabled a b c d = (do
      let (sa, av) ← decodeFinite af
      let (sb, bv) ← decodeFinite bf
      let (sc, cv) ← decodeFinite cf
      let r := graphicsRoundingMode mode
      let z := if (sa ^^ sb) == sc then sc else r == .towardNegative
      graphicsRound r z ((av*bv+cv)*binaryScale scale)) := by
  simp only [graphicsFMAWords]
  rw [decodeGraphicsInput_agrees, decodeGraphicsInput_agrees, decodeGraphicsInput_agrees]
  cases decodeGraphicsInput (unpackFields (f := singleFormat) a) with
  | none => rfl
  | some av =>
    cases decodeGraphicsInput (unpackFields (f := singleFormat) b) with
    | none => rfl
    | some bv =>
      cases decodeGraphicsInput (unpackFields (f := singleFormat) c) with
      | none => rfl
      | some cv =>
        change graphicsFMA mode _ _ _ _ _ _ _ _ _ _ _ = _
        rw [graphicsFMA_correct]
        rfl

/-- **Source:** Russinoff, §§22.2–22.4 and Theorem 22.1, normal source operands.
**Definition:** Execute the structural FMA path for three normal binary32 words.
**Rationale:** The aligned sign and severe flag select cancellation and early tiny
outputs before the normalizer. The regular path executes guard extraction,
rounding and finite packing or overflow.
**Formalization:** Classify the three incoming encodings before entering the
normal-operand datapath. -/
def graphicsNormalWords (mode : Fin 6) (enabled : Bool) (a b c d : BitVec 32) : Option (BitVec 32) :=
  let af := unpackFields (f := singleFormat) a
  let bf := unpackFields (f := singleFormat) b
  let cf := unpackFields (f := singleFormat) c
  let (op, rebase) := graphicsNormalWordsPreparation enabled a b c d
  let distance := (op.largeExponent - op.smallExponent).toNat
  let sub := af.negative ^^ bf.negative ^^ cf.negative
  let r := graphicsRoundingMode mode
  let z := if sub then r == .towardNegative else cf.negative
  if classify af = .normal ∧ classify bf = .normal ∧ classify cf = .normal then
    let inputs := graphicsAlignedAddends op.large op.small distance sub
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 sub op.negative inputs.2.2
    if result.2.2 && !inputs.2.2 then some (packFields (zeroFields singleFormat z))
    else if result.2.2 || decide (rebase < 896) then some (graphicsTinyWord r result.2.1)
    else graphicsFinishPacket r rebase.toNat
      (graphicsRoundPacket op.large op.small distance rebase.toNat sub op.negative)
  else none

private theorem graphicsNormalZeroSign (r : RoundingMode) (product addend : Bool) :
    (if product ^^ addend then r == .towardNegative else addend) =
      if product == addend then addend else r == .towardNegative := by
  cases product <;> cases addend <;> rfl

/-- **Source:** Russinoff, §§22.2–22.4 and Theorem 22.1, normal input operands.
**Statement:** The structural graphics datapath agrees with the encoded exact
reference for every triple of normal binary32 inputs, rounding mode, and scale.
**Proof:** Normal preparation gives the exact terms and eliminates the lift.
Near subtraction detects exact zeros and resolves the sign. Otherwise an early
exponent cutoff selects the verified tiny word, or the prepared rounding theorem
and the output mux certify the normalizer and final packing.
**Formalization:** This includes opposite signs at every exponent distance,
exact cancellation, subnormal outputs, overflow, and both scale clamps. -/
theorem graphicsNormalWords_correct (mode : Fin 6) (enabled : Bool) (a b c d : BitVec 32) :
    let af := unpackFields (f := singleFormat) a
    let bf := unpackFields (f := singleFormat) b
    let cf := unpackFields (f := singleFormat) c
    classify af = .normal → classify bf = .normal → classify cf = .normal →
      graphicsNormalWords mode enabled a b c d = graphicsFMAWords mode enabled a b c d := by
  let af := unpackFields (f := singleFormat) a
  let bf := unpackFields (f := singleFormat) b
  let cf := unpackFields (f := singleFormat) c
  let op := graphicsNormalOperands af bf cf
  let distance := (op.largeExponent-op.smallExponent).toNat
  let sub := af.negative ^^ bf.negative ^^ cf.negative
  let control := graphicsScaleControl enabled d.toInt af bf cf
  let rb := control.afterLift + op.largeExponent + 794
  let scale := control.effective
  let r := graphicsRoundingMode mode
  let z := if (af.negative ^^ bf.negative) == cf.negative then cf.negative else r == .towardNegative
  let inputs := graphicsAlignedAddends op.large op.small distance sub
  let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 sub op.negative inputs.2.2
  change classify af = .normal → classify bf = .normal → classify cf = .normal → _
  intro ha hb hc
  have lift := graphicsScaleControl_normal_addend enabled d.toInt af bf cf hc
  have scaleEq : scale = control.afterLift := by
    change control.lift = false at lift
    simp only [scale, GraphicsScale.effective, lift, Bool.false_eq_true, ite_false, Int.add_zero]
  have ⟨order, largeNormal, _⟩ := graphicsNormalOperands_bounds af bf cf
  change op.smallExponent ≤ op.largeExponent at order
  have ⟨_, smallUpper⟩ := graphicsNormalOperands_upper af bf cf
  have largeNz : op.large.toNat ≠ 0 := by
    change 2^46 ≤ op.large.toNat at largeNormal
    omega
  let p := (op.large.toNat : Rat) * binaryScale (scale + op.largeExponent - 302)
  let q := (op.small.toNat : Rat) * binaryScale (scale + op.smallExponent - 302)
  let m := if sub then p-q else p+q
  let sum := if op.negative then -m else m
  let av := (graphicsOperand (normalCoeff af) af.negative ((af.exponent.toNat : Int) - 150)).value
  let bv := (graphicsOperand (normalCoeff bf) bf.negative ((bf.exponent.toNat : Int) - 150)).value
  let cv := (graphicsOperand (normalCoeff cf) cf.negative ((cf.exponent.toNat : Int) - 150)).value
  have val := graphicsNormalOperands_signedValue af bf cf scale ha hb hc
  rw [normalDecode_agrees af ha, normalDecode_agrees bf hb, normalDecode_agrees cf hc] at val
  change some ((av*bv+cv)*binaryScale scale) = some sum at val
  have value : graphicsFMAWords mode enabled a b c d = graphicsRound r z sum := by
    rw [graphicsFMAWords_effective, normalDecode_agrees af ha, normalDecode_agrees bf hb, normalDecode_agrees cf hc]
    change graphicsRound r z ((av*bv+cv)*binaryScale scale) = _
    rw [Option.some.inj val]
  rw [value]
  have zEq : (if sub then r == .towardNegative else cf.negative) = z :=
    graphicsNormalZeroSign r (af.negative ^^ bf.negative) cf.negative
  have selected : graphicsNormalWords mode enabled a b c d =
      (if result.2.2 && !inputs.2.2 then some (packFields (zeroFields singleFormat z))
      else if result.2.2 || decide (rb < 896) then some (graphicsTinyWord r result.2.1)
      else graphicsFinishPacket r rb.toNat
        (graphicsRoundPacket op.large op.small distance rb.toNat sub op.negative)) := by
    simp only [graphicsNormalWords, graphicsNormalWordsPreparation]
    change (if classify af = .normal ∧ classify bf = .normal ∧ classify cf = .normal
      then (if result.2.2 && !inputs.2.2 then some (packFields (zeroFields singleFormat
        (if sub then r == .towardNegative else cf.negative))) else _) else none) = _
    erw [ite_eq_left ⟨ha, hb, hc⟩, zEq]
    rfl
  rw [selected]
  have normalCase (clear : result.2.2 = false) (nz : sum ≠ 0) (sign : result.2.1 = decide (sum < 0))
      (finish : ∀ (sumExp : Nat), (sumExp : Int) = scale + op.largeExponent + 794 →
          896 ≤ sumExp → graphicsFinishPacket r sumExp
            (graphicsRoundPacket op.large op.small distance sumExp sub op.negative) =
              graphicsRound r z sum) :
      (if result.2.2 && !inputs.2.2 then some (packFields (zeroFields singleFormat z))
      else if result.2.2 || decide (rb < 896) then some (graphicsTinyWord r result.2.1)
      else graphicsFinishPacket r rb.toNat
        (graphicsRoundPacket op.large op.small distance rb.toNat sub op.negative)) =
          graphicsRound r z sum := by
    simp only [clear, Bool.false_and, Bool.false_eq_true, ite_false, Bool.false_or, decide_eq_true_eq]
    by_cases early : rb < 896
    · erw [ite_eq_left early]
      have tiny : sum.abs < binaryScale (-150) := graphicsPrepared_tinyMagnitude
        op.large op.small op.largeExponent op.smallExponent scale sub op.negative order
          (by rwa [scaleEq])
      rw [graphicsRound_small r z sum nz tiny, ← sign, graphicsTinyWord_agrees]
      rfl
    · erw [ite_eq_right early]
      have inRange : 896 ≤ rb.toNat := by omega
      have rebase : (rb.toNat : Int) = scale + op.largeExponent + 794 := by
        rw [Int.toNat_of_nonneg (by omega), scaleEq]
      exact finish _ rebase inRange
  by_cases adding : sub = false
  · have ⟨_, sign, clear⟩ := graphicsAlignedMagnitude_add op.large op.small distance op.negative
    have pos : 0 < m := graphicsPrepared_positive op.large op.small op.largeExponent op.smallExponent
      scale sub largeNz (fun h => False.elim (Bool.false_ne_true (adding.symm.trans h)))
    have ⟨nz, signSum, _⟩ := graphicsPositiveSigned op.negative m pos
    apply normalCase (by simpa only [result, inputs, adding] using clear) nz
      (by rw [signSum]; simpa only [result, inputs, adding] using sign)
    intro sumExp rebase inRange
    have ⟨ns, nzWord, _, shift⟩ := graphicsRoundPacket_normalAdd_bounds
      op.large op.small distance sumExp op.negative inRange largeNormal
    simpa only [adding, sum, m, Bool.false_eq_true, ite_false] using
      graphicsPrepared_finish r z op.large op.small op.largeExponent op.smallExponent scale
        false op.negative sumExp order rebase inRange ns nzWord
        (fun h => False.elim (Bool.false_ne_true h)) (fun _ => Nat.le_trans shift (by decide))
  · have subtracting : sub = true := Bool.eq_true_of_ne_false adding
    by_cases near : op.largeExponent ≤ op.smallExponent + 1
    · have close : distance ≤ 1 := by dsimp only [distance]; omega
      have ⟨exact, severeEquality, _⟩ := graphicsNearSubtract_bounds op.large op.small distance op.negative close
      have zero := graphicsNearSubtract_zero op.large op.small op.largeExponent op.smallExponent
        scale op.negative order near
      change (graphicsAlignedMagnitude _ _ true op.negative _).2.2 = true ↔
        graphicsSubtractValue op.large op.small op.largeExponent op.smallExponent scale op.negative = 0 at zero
      have sameSum : graphicsSubtractValue op.large op.small op.largeExponent op.smallExponent
          scale op.negative = sum := by simp only [graphicsSubtractValue, sum, m, subtracting, ite_true, p, q]
      by_cases hz : sum = 0
      · rw [sameSum] at zero
        have flag : result.2.2 = true := by
          simpa only [result, inputs, subtracting] using zero.mpr hz
        have noTail : inputs.2.2 = false := by simpa only [inputs, subtracting] using exact
        rw [flag, noTail, hz]
        rfl
      · have clearT : (graphicsAlignedMagnitude
          (graphicsAlignedAddends op.large op.small distance true).1
          (graphicsAlignedAddends op.large op.small distance true).2.1 true op.negative
          (graphicsAlignedAddends op.large op.small distance true).2.2).2.2 = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          exact hz (sameSum.symm.trans (zero.mp h))
        have clear : result.2.2 = false := by simpa only [result, inputs, subtracting] using clearT
        have hs := graphicsNearSubtract_sign op.large op.small op.largeExponent op.smallExponent
          scale op.negative order near clearT
        rw [sameSum] at hs
        apply normalCase clear hz (by simpa only [result, inputs, subtracting] using hs)
        intro sumExp rebase inRange
        have different : op.large.toNat * 2^distance ≠ op.small.toNat := by
          intro eq
          exact Bool.false_ne_true (clearT.symm.trans (severeEquality.mpr eq))
        simpa only [subtracting, sameSum] using
          graphicsNearSubtract_finish r z op.large op.small op.largeExponent op.smallExponent
            scale op.negative sumExp order near rebase inRange different
    · have far : 2 ≤ distance := by dsimp only [distance]; omega
      have positive : 0 < m := graphicsPrepared_positive op.large op.small op.largeExponent op.smallExponent
        scale sub largeNz (fun _ => ⟨by omega, largeNormal⟩)
      have ⟨nz, signSum, _⟩ := graphicsPositiveSigned op.negative m positive
      have ⟨ns, _, packetSign, _⟩ := graphicsRoundPacket_farSub_bounds op.large op.small distance 896
        op.negative (by decide) largeNormal smallUpper far
      have clear : result.2.2 = false := by simpa only [result, inputs, subtracting] using ns
      have sign : result.2.1 = decide (sum < 0) := by
        rw [signSum]
        change result.2.1 = op.negative
        simpa only [result, inputs, subtracting, graphicsRoundPacket] using packetSign
      apply normalCase clear nz sign
      intro sumExp rebase inRange
      have sameSum : graphicsSubtractValue op.large op.small op.largeExponent op.smallExponent
          scale op.negative = sum := by simp only [graphicsSubtractValue, sum, m, subtracting, ite_true, p, q]
      simpa only [subtracting, sameSum] using
        graphicsFarSubtract_finish r z op.large op.small op.largeExponent op.smallExponent
          scale op.negative sumExp (by omega) rebase inRange largeNormal smallUpper

end FormalArithmetic.Datapath
