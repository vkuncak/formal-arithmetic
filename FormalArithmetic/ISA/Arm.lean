import FormalArithmetic.Float.PrecisionRounding
import FormalArithmetic.Float.Format
import FormalArithmetic.Float.ScaledRoot

/-!
# AArch32 floating-point results and status

The three formats in Chapter 14 have an implicit leading bit. The processor
always returns a result and accumulates exception flags in the FPSCR.
The flags can describe more than one event in an instruction. For example,
flushing a negative subnormal divisor to negative zero can signal both
input denormal and division by zero.

Decode the rounding field from the original status word at instruction entry.
Bits 23:22 use the AArch32 hardware order also used by `fpscr-rc` in the
accompanying ACL2 sources: nearest even, toward positive, toward negative,
toward zero. Read input flushing and default NaN separately. The output status
is the original word with newly raised bits set.

A signaling NaN has priority over all quiet NaNs, and leftmost wins within
each class. In fused arithmetic the order is addend, then the two factors.
An undefined product of infinity and zero takes priority over a quiet NaN
addend. Subtraction flips the second sign only for the arithmetic cases,
so it does not flip a propagated NaN payload.

The common rounding path uses the exact magnitude before rounding to
test for tininess. On the gradual path an exact subnormal raises neither
underflow nor inexact. A tiny inexact value can round all the way up to the
smallest normal and still raise both flags. On the flushed path a tiny
nonzero SP or DP value raises underflow and returns signed zero, leaving
the inexact flag as it was on entry.

Source: Russinoff §§14.1–14.3 and the accompanying
[ACL2 exception specification](https://github.com/acl2/acl2/blob/1552bf78633132de2f27267bed4f5848ec13c8ea/books/rtl/rel11/lib/excps.lisp).
-/

set_option autoImplicit false

namespace FormalArithmetic.ISA.Arm

open FormalArithmetic.Float

/-- **Source:** Russinoff §§14.1–14.3 and the cited ACL2 reference.
**Definition:** The three AArch32 data formats used by Chapters 14 and 16–21.
**Rationale:** Use one case per supported data format.
**Formalization:** Each case maps to the Chapter 5 format. -/
inductive Precision where
  | half | single | double
  deriving DecidableEq

/-- **Source:** Russinoff §§14.1–14.3 and the cited ACL2 reference.
**Definition:** Chapter 5 format parameters for the architectural operand width.
**Rationale:** Reuse the checked decoder and encoder for each format.
**Formalization:** This index determines the operand and result widths. -/
abbrev Precision.format : Precision → Format
  | .half => halfFormat
  | .single => singleFormat
  | .double => doubleFormat

/-- **Source:** Russinoff §§14.1–14.3 and the cited ACL2 reference.
**Definition:** The data field and cumulative 32-bit FPSCR returned by a scalar instruction.
**Rationale:** Keep the result bits and updated exception flags together.
**Formalization:** The data width depends on the format. -/
structure Result (f : Format) where
  data : BitVec f.width
  fpscr : BitVec 32
  deriving DecidableEq

/-- **Source:** Russinoff §§14.1–14.3 and the cited ACL2 reference.
**Definition:** Decode the AArch32 FPSCR rounding field as read by the source reference.
**Rationale:** Decode the high and low bits in hardware order.
**Formalization:** Only bits 23 and 22 of the status word are read. -/
def roundingMode (fpscr : BitVec 32) : RoundingMode :=
  if fpscr.getLsbD 23 then
    if fpscr.getLsbD 22 then .towardZero else .towardNegative
  else
    if fpscr.getLsbD 22 then .towardPositive else .nearestEven

/-- **Source:** Russinoff §§14.1–14.3 and the cited ACL2 reference.
**Definition:** The exponent of the smallest normal value of the format.
**Rationale:** The lowest normal biased exponent is one.
**Formalization:** Subtract the bias using signed arithmetic. -/
def minNormalExponent (f : Format) : Int := 1 - (f.bias : Int)

/-- **Source:** Russinoff §§14.1–14.3 and the cited ACL2 reference.
**Definition:** Largest normal magnitude, with all significand bits set in the top normal binade.
**Rationale:** Use the top finite exponent and the all-ones significand.
**Formalization:** Interpret the integer coefficient on its binary grid. -/
def maxNormal (f : Format) : Rat :=
  ((2 ^ f.precision - 1 : Nat) : Rat) * binaryScale ((f.bias : Int) + 1 - f.precision)

private def zero (f : Format) (s : Bool) := packFields (zeroFields f s)
private def infinity (f : Format) (s : Bool) := packFields (infinityFields f s)
private def flags (r : BitVec 32) (mask : Nat) := r ||| BitVec.ofNat 32 mask

private def encode (f : Format) (sign : Bool) (x : Rat) (r : BitVec 32) :
    Option (Result f) :=
  (encodeFinite f sign x).map fun fields => ⟨packFields fields, r⟩

/-- **Source:** Russinoff §§14.1–14.3 and the cited ACL2 reference.
**Definition:** Apply §14.3 to an exact result. The zero sign is determined by the operation.
The optional result exposes the exact encoder's admission check.
**Rationale:** Check tininess before rounding and choose the applicable grid.
**Formalization:** OR the exception bits into the existing status. -/
def finish (p : Precision) (r : BitVec 32) (signOfZero : Bool) (x : Rat) :
    Option (Result p.format) :=
  let f := p.format
  let mode := roundingMode r
  let negative := decide (x < 0)
  if x = 0 then some ⟨zero f signOfZero, r⟩
  else if x.abs < binaryScale (minNormalExponent f) then
    if r.getLsbD 24 && p != .half then
      some ⟨zero f negative, flags r 8⟩
    else
      let rounded := roundDenormal mode f.precision (minNormalExponent f) x
      encode f negative rounded.value (if rounded.inexact then flags r 24 else r)
  else
    let rounded := roundPrecision mode f.precision x
    if maxNormal f < rounded.value.abs then
      let status := flags r 20
      if mode == .nearestEven || mode == (if negative then .towardNegative else .towardPositive)
      then some ⟨infinity f negative, status⟩
      else encode f negative (if negative then -maxNormal f else maxNormal f) status
    else encode f negative rounded.value (if rounded.inexact then flags r 16 else r)

/-- **Source:** Russinoff §§14.1–14.3 and the cited ACL2 reference.
**Statement:** An exact zero is returned with the supplied sign and the incoming status.
**Proof:** Reduce the exact-zero branch.
**Formalization:** The reference returns the requested signed zero. -/
theorem finish_zero (p : Precision) (r : BitVec 32) (sign : Bool) :
    finish p r sign 0 = some ⟨packFields (zeroFields p.format sign), r⟩ := by
  simp [finish, zero]

/-- **Source:** Russinoff §§14.1–14.3 and the cited ACL2 reference.
**Statement:** When FZ applies, tininess flushes to signed zero and sets UFC.
**Proof:** The hypotheses select the before-rounding tininess branch and FZ.
**Formalization:** The only newly raised flag is UFC. -/
theorem finish_flush (p : Precision) (r : BitVec 32) (sign : Bool) (x : Rat)
    (hn : x ≠ 0) (ht : x.abs < binaryScale (minNormalExponent p.format))
    (hf : r.getLsbD 24 = true) (hp : p ≠ .half) :
    finish p r sign x =
      some ⟨packFields (zeroFields p.format (decide (x < 0))), r ||| BitVec.ofNat 32 8⟩ := by
  simp [finish, zero, flags, hn, ht, hf, hp]

private def classOf {f : Format} (w : BitVec f.width) := classify (unpackFields w)
private def signOf {f : Format} (w : BitVec f.width) := (unpackFields w).negative
private def valueOf {f : Format} (w : BitVec f.width) := (decodeFinite (unpackFields w)).map Prod.snd

private def flushInput (p : Precision) (r : BitVec 32) (w : BitVec p.format.width) :
    BitVec p.format.width × BitVec 32 :=
  if r.getLsbD 24 && classOf w == .denormal then
    (zero p.format (signOf w), if p == .half then r else flags r 128)
  else (w, r)

private def chosenNaN {f : Format} (r : BitVec 32) (invalid : Bool)
    (operands : List (BitVec f.width)) : Option (Result f) :=
  let copy := fun w => if r.getLsbD 25 then indefiniteNaN f else quietNaN w
  match operands.find? (fun w => classOf w == .signalingNaN) with
  | some w => some ⟨copy w, flags r 1⟩
  | none =>
    if invalid then some ⟨indefiniteNaN f, flags r 1⟩
    else (operands.find? (fun w => classOf w == .quietNaN)).map fun w => ⟨copy w, r⟩

/-- **Source:** Russinoff §14.3 and the zero-sign rules of §12.4.
**Definition:** Compute the sign of an exact zero from a sum.
**Rationale:** Equal signs agree, while opposite signs use the directed rounding rule.
**Formalization:** For fused addition, pass the product sign and the addend sign. -/
def sumZeroSign (r : BitVec 32) (a b : Bool) :=
  if a == b then a else roundingMode r == .towardNegative

/-- **Source:** Russinoff §§14.1–14.3 and the cited ACL2 reference.
**Definition:** The four scalar binary operations in §14.2.
**Rationale:** Identify the four numerical operations independently of encoding policy.
**Formalization:** Subtraction uses a sign adjustment only after NaN handling. -/
inductive Binary where
  | add | sub | mul | div
  deriving DecidableEq

/-- **Source:** Russinoff §§14.1–14.3 and the cited ACL2 reference.
**Definition:** Execute the AArch32 nontrapping scalar binary reference on encoded operands.
**Rationale:** Resolve noncomputational cases before operating on exact values.
**Formalization:** The final encoding and newly raised flags come from finish. -/
def binary (p : Precision) (op : Binary) (r : BitVec 32)
    (a b : BitVec p.format.width) : Option (Result p.format) :=
  let f := p.format
  let (a, r) := flushInput p r a
  let (b, r) := flushInput p r b
  let aInf := classOf a == .infinity
  let bInf := classOf b == .infinity
  let aZero := classOf a == .zero
  let bZero := classOf b == .zero
  let sa := signOf a
  let sb := signOf b ^^ (op == .sub)
  let invalid := match op with
    | .add | .sub => aInf && bInf && (sa != sb)
    | .mul => (aInf && bZero) || (bInf && aZero)
    | .div => (aZero && bZero) || (aInf && bInf)
  match chosenNaN r invalid [a,b] with
  | some result => some result
  | none =>
    match op with
    | .add | .sub =>
      if aInf then some ⟨infinity f sa, r⟩ else if bInf then some ⟨infinity f sb, r⟩ else do
        let av ← valueOf a
        let bv ← valueOf b
        finish p r (sumZeroSign r sa sb) (if op == .sub then av - bv else av + bv)
    | .mul =>
      if aInf || bInf then some ⟨infinity f (sa ^^ sb), r⟩ else do
        let av ← valueOf a
        let bv ← valueOf b
        finish p r (sa ^^ sb) (av * bv)
    | .div =>
      if aInf then some ⟨infinity f (sa ^^ sb), r⟩
      else if bZero then some ⟨infinity f (sa ^^ sb), flags r 2⟩
      else if bInf then some ⟨zero f (sa ^^ sb), r⟩
      else do
        let av ← valueOf a
        let bv ← valueOf b
        finish p r (sa ^^ sb) (av / bv)

/-- **Source:** Russinoff §§14.1–14.3 and the cited ACL2 reference.
**Definition:** The §14.2 fused reference in addend, factor, factor order.
**Rationale:** Classify all three words before evaluating an exact sum of a product and addend.
**Formalization:** The operand order for NaNs is addend first. -/
def fused (p : Precision) (r : BitVec 32) (a b c : BitVec p.format.width) :
    Option (Result p.format) :=
  let f := p.format
  let (a,r) := flushInput p r a
  let (b,r) := flushInput p r b
  let (c,r) := flushInput p r c
  let sa := signOf a
  let productSign := signOf b ^^ signOf c
  let bClass := classOf b
  let cClass := classOf c
  let aInf := classOf a == .infinity
  let productInf :=
    (bClass == .infinity && (cClass == .normal || cClass == .denormal || cClass == .infinity)) ||
    (cClass == .infinity && (bClass == .normal || bClass == .denormal))
  let invalid :=
    (bClass == .infinity && cClass == .zero) || (cClass == .infinity && bClass == .zero) ||
    (aInf && productInf && sa != productSign)
  match chosenNaN r invalid [a,b,c] with
  | some result => some result
  | none =>
    if productInf then some ⟨infinity f productSign, r⟩ else if aInf then some ⟨a, r⟩ else do
      let av ← valueOf a
      let bv ← valueOf b
      let cv ← valueOf c
      finish p r (sumZeroSign r sa productSign) (av + bv * cv)

/-- **Source:** Russinoff §§14.1–14.3 and the cited ACL2 reference.
**Definition:** The §14.2 square-root reference. Chapter 7 supplies the odd approximation
at two extra bits used by the accompanying architectural specification.
**Rationale:** Pass a positive finite input to the odd root approximation.
**Formalization:** The precision argument counts all bits below the first, so p+1 gives p+2 bits. -/
def squareRoot (p : Precision) (r : BitVec 32) (a : BitVec p.format.width) :
    Option (Result p.format) :=
  let (a,r) := flushInput p r a
  let cls := classOf a
  match chosenNaN r (signOf a && cls != .zero && cls != .quietNaN) [a] with
  | some result => some result
  | none =>
    if cls == .zero || cls == .infinity then some ⟨a,r⟩
    else do
      let av ← valueOf a
      finish p r false (rootApprox av (p.format.precision + 1))

/-- **Source:** Russinoff §§14.1–14.3 and the cited ACL2 reference.
**Definition:** The Chapter 16 FSCALE reference, with the exact shift exponent as an integer.
**Rationale:** A signed exponent changes the exact weight of every bit by the same factor.
**Formalization:** Apply common result rounding once after scaling. -/
def scale (p : Precision) (r : BitVec 32) (a : BitVec p.format.width) (exponent : Int) :
    Option (Result p.format) :=
  let (a,r) := flushInput p r a
  match chosenNaN r false [a] with
  | some result => some result
  | none =>
    if classOf a == .zero || classOf a == .infinity then some ⟨a,r⟩
    else do
      let av ← valueOf a
      finish p r (signOf a) (av * binaryScale exponent)

private theorem finite_class {f : Format} (w : BitVec f.width) (s : Bool) (x : Rat)
    (h : decodeFinite (unpackFields w) = some (s,x)) :
    signOf w = s ∧ (classOf w == .infinity) = false ∧
    (classOf w == .signalingNaN) = false ∧ (classOf w == .quietNaN) = false := by
  have soundSign : signOf w = s := by
    unfold decodeFinite at h
    split at h <;> simp_all [signOf]
  refine ⟨soundSign, ?_⟩
  unfold decodeFinite at h
  split at h <;> simp_all [classOf]

/-- **Source:** Russinoff §§14.2–14.3, finite multiplication path.
**Statement:** With operand flushing disabled, a finite multiply reaches
the common rounding path with the exact product and the product sign.
**Proof:** Finite decodings eliminate the NaN and infinity cases.
**Formalization:** The original FPSCR enters the rounding path. -/
theorem binary_mul_finite (p : Precision) (r : BitVec 32) (a b : BitVec p.format.width)
    (sa sb : Bool) (x y : Rat) (hf : r.getLsbD 24 = false)
    (ha : decodeFinite (unpackFields a) = some (sa,x))
    (hb : decodeFinite (unpackFields b) = some (sb,y)) :
    binary p .mul r a b = finish p r (sa ^^ sb) (x*y) := by
  obtain ⟨sa', ai, asn, aqn⟩ := finite_class a sa x ha
  obtain ⟨sb', bi, bsn, bqn⟩ := finite_class b sb y hb
  have flush (w : BitVec p.format.width) : flushInput p r w = (w,r) := by
    unfold flushInput
    rw [hf]
    rfl
  simp [binary, flush, sa', sb', ai, asn, aqn, bi, bsn, bqn, chosenNaN, valueOf, ha, hb] <;> cases sb <;> rfl

/-- **Source:** Russinoff §§14.2–14.3, finite addition path.
**Statement:** With input flushing disabled, the common rounding path receives
the exact sum and the sign for zero.
**Proof:** Use the finite decodings to eliminate NaNs and infinities.
**Formalization:** Apply the original FPSCR to the final sum. -/
theorem binary_add_finite (p : Precision) (r : BitVec 32) (a b : BitVec p.format.width)
    (sa sb : Bool) (x y : Rat) (hf : r.getLsbD 24 = false)
    (ha : decodeFinite (unpackFields a) = some (sa,x))
    (hb : decodeFinite (unpackFields b) = some (sb,y)) :
    binary p .add r a b = finish p r (sumZeroSign r sa sb) (x+y) := by
  obtain ⟨sa', ai, asn, aqn⟩ := finite_class a sa x ha
  obtain ⟨sb', bi, bsn, bqn⟩ := finite_class b sb y hb
  have flush (w : BitVec p.format.width) : flushInput p r w = (w,r) := by
    unfold flushInput
    rw [hf]
    rfl
  simp [binary, flush, sa', sb', ai, asn, aqn, bi, bsn, bqn, chosenNaN, valueOf, ha, hb] <;>
    cases sb <;> rfl

/-- **Source:** Russinoff §§14.2–14.3, finite fused arithmetic.
**Statement:** With operand flushing disabled, finite fused arithmetic
rounds the sum of the addend and the exact product.
**Proof:** Finite decodings eliminate all early-result cases.
**Formalization:** Addend first is the architectural operand order. -/
theorem fused_finite (p : Precision) (r : BitVec 32) (a b c : BitVec p.format.width)
    (sa sb sc : Bool) (x y z : Rat) (hf : r.getLsbD 24 = false)
    (ha : decodeFinite (unpackFields a) = some (sa,x))
    (hb : decodeFinite (unpackFields b) = some (sb,y))
    (hc : decodeFinite (unpackFields c) = some (sc,z)) :
    fused p r a b c = finish p r (sumZeroSign r sa (sb ^^ sc)) (x+y*z) := by
  obtain ⟨sa', ai, asn, aqn⟩ := finite_class a sa x ha
  obtain ⟨sb', bi, bsn, bqn⟩ := finite_class b sb y hb
  obtain ⟨sc', ci, csn, cqn⟩ := finite_class c sc z hc
  have flush (w : BitVec p.format.width) : flushInput p r w = (w,r) := by
    unfold flushInput
    rw [hf]
    rfl
  simp [fused, flush, sa', sb', sc', ai, asn, aqn, bi, bsn, bqn, ci, csn, cqn,
    chosenNaN, valueOf, ha, hb, hc]

/-- **Source:** Russinoff §§14.1–14.3 and the cited ACL2 reference.
**Statement:** Positive single-precision finite divided by negative zero sets the
divide-by-zero flag and returns negative infinity.
**Proof:** Evaluate classification, signed infinity, and the divide-by-zero flag.
**Formalization:** The example fixes SP encodings and clear initial status. -/
theorem divide_negative_zero :
    binary .single .div 0 0x3f800000 0x80000000 = some ⟨0xff800000, 2⟩ := by decide

/-- **Source:** Russinoff §§14.1–14.3 and the cited ACL2 reference.
**Statement:** A signaling NaN factor has priority over a quiet NaN addend, and its
payload is retained after quieting when DN is clear.
**Proof:** Evaluate the signaling-NaN pass before the quiet-NaN pass.
**Formalization:** The payload 9 survives and the quiet bit is set. -/
theorem fused_nan_priority :
    fused .single 0 0x7fc00005 0x7f800009 0x3f800000 = some ⟨0x7fc00009, 1⟩ := by decide

/-- **Source:** Russinoff §§14.1–14.3 and the cited ACL2 reference.
**Statement:** Infinity times zero signals invalid even with a quiet NaN addend.
**Proof:** Evaluate the invalid-product case before the quiet-NaN pass.
**Formalization:** The example compares the complete result and status. -/
theorem fused_invalid_product :
    fused .single 0 0x7fc00005 0x7f800000 0 = some ⟨indefiniteNaN singleFormat, 1⟩ := by decide

end FormalArithmetic.ISA.Arm
