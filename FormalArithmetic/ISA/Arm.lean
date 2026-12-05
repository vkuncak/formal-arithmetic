import FormalArithmetic.Float.EncodeRounded
import FormalArithmetic.Float.Format
import FormalArithmetic.Float.ScaledRoot

/-!
# AArch32 floating-point results and status

What should division return when the divisor is so small that the input
controls turn it into zero? In the AArch32 scalar model of Chapter 14, a
positive normal numerator divided by a negative single-precision subnormal
can produce negative infinity. With flushing enabled, the divisor becomes
negative zero, raising the input-denormal flag. The division then raises
divide-by-zero. Both events appear in the same floating-point status and
control register (FPSCR), alongside any flags already set.

The controls apply at distinct points in the instruction. Bits 23 and 22
of the incoming FPSCR select nearest-even, toward positive, toward negative,
or toward zero in that order. Input flushing changes the operands that
reach arithmetic. Default-NaN control determines which NaN word reaches the
destination. When propagating NaNs, a signaling NaN has priority over quiet
NaNs, and the first operand in each class wins. For fused multiply-add the
order is addend, then factors. An undefined product of infinity and zero
takes priority over a quiet NaN addend. Subtraction changes the second
operand's sign for arithmetic while preserving a propagated NaN payload.

Two normal operands can expose the output policy without triggering input
flushing. Subtract the smallest positive binary32 normal from the next
larger binary32 number. Their exact difference is $2^{-149}$. Gradual
underflow preserves this single subnormal unit with no new flags. With
flushing enabled the same difference gives positive zero and raises
underflow, leaving the inexact flag as it was. More generally, the test
for tininess uses the exact magnitude before rounding. A tiny inexact result
can therefore round up to the smallest normal and still raise both flags.

Wikipedia illustrates the even spacing of subnormals near zero. Bagnara
and coauthors work through cancellation and underflow when reasoning about
IEEE arithmetic. The companion specification supplies the AArch32-specific
flag and NaN rules used in §§14.1–14.3.
[Subnormal numbers](https://en.wikipedia.org/wiki/Subnormal_number) ·
[Correct approximation of IEEE 754 floating-point arithmetic for program verification](https://doi.org/10.1007/s10601-021-09322-9) ·
[ACL2 exception specification](https://github.com/acl2/acl2/blob/1552bf78633132de2f27267bed4f5848ec13c8ea/books/rtl/rel11/lib/excps.lisp)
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

/-- **Source:** Russinoff §14.1, input flushing.
**Definition:** The effective operand word together with FPSCR after input-denormal processing.
**Rationale:** A numerical datapath can share the architectural signed-zero and IDC handling.
**Formalization:** Applying this function successively preserves cumulative flags for all operands. -/
def effectiveInput (p : Precision) (r : BitVec 32) (a : BitVec p.format.width) :
    BitVec p.format.width × BitVec 32 := flushInput p r a

/-- **Source:** Russinoff §§14.2–14.3, finite effective operands for addition.
**Statement:** Two finite post-flush operands reach the common rounding path with their exact sum and updated FPSCR.
**Proof:** Use the decoded effective operands to exclude each NaN and infinity case.
**Formalization:** Both settings of FZ are admitted and any IDC bits raised on input are carried to the result. -/
theorem binary_add_effective (p : Precision) (r : BitVec 32) (a b : BitVec p.format.width)
    (sa sb : Bool) (x y : Rat)
    (ha : decodeFinite (unpackFields (effectiveInput p r a).1) = some (sa,x))
    (hb : decodeFinite (unpackFields (effectiveInput p (effectiveInput p r a).2 b).1) = some (sb,y)) :
    let finalStatus := (effectiveInput p (effectiveInput p r a).2 b).2
    binary p .add r a b = finish p finalStatus (sumZeroSign finalStatus sa sb) (x+y) := by
  obtain ⟨sa', ai, asn, aqn⟩ := finite_class _ sa x ha
  obtain ⟨sb', bi, bsn, bqn⟩ := finite_class _ sb y hb
  simp only [effectiveInput] at ha hb sa' ai asn aqn sb' bi bsn bqn
  simp [binary, effectiveInput, sa', sb', ai, asn, aqn, bi, bsn, bqn, chosenNaN, valueOf, ha, hb] <;>
    cases sb <;> rfl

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

/-- **Source:** Russinoff §§14.2–14.3, finite effective operands for fused addition.
**Statement:** Three finite post-flush operands reach a single rounding of the exact product plus addend.
**Proof:** Use the decoded effective operands to exclude exceptional classifications before the fused calculation.
**Formalization:** The addend is first and the final FPSCR includes input-denormal handling on all three words. -/
theorem fused_effective (p : Precision) (r : BitVec 32) (a b c : BitVec p.format.width)
    (sa sb sc : Bool) (x y z : Rat)
    (ha : decodeFinite (unpackFields (effectiveInput p r a).1) = some (sa,x))
    (hb : decodeFinite (unpackFields (effectiveInput p (effectiveInput p r a).2 b).1) = some (sb,y))
    (hc : decodeFinite (unpackFields
      (effectiveInput p (effectiveInput p (effectiveInput p r a).2 b).2 c).1) = some (sc,z)) :
    let finalStatus := (effectiveInput p (effectiveInput p (effectiveInput p r a).2 b).2 c).2
    fused p r a b c = finish p finalStatus (sumZeroSign finalStatus sa (sb ^^ sc)) (x+y*z) := by
  obtain ⟨sa', ai, asn, aqn⟩ := finite_class _ sa x ha
  obtain ⟨sb', bi, bsn, bqn⟩ := finite_class _ sb y hb
  obtain ⟨sc', ci, csn, cqn⟩ := finite_class _ sc z hc
  simp only [effectiveInput] at ha hb hc sa' ai asn aqn sb' bi bsn bqn sc' ci csn cqn
  simp [fused, effectiveInput, sa', sb', sc', ai, asn, aqn, bi, bsn, bqn, ci, csn, cqn,
    chosenNaN, valueOf, ha, hb, hc]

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

/-!
## Existence of results and accumulation of status

A datapath consumes a word even when that word encodes a special result such
as infinity. The exact finite encoder used inside the model can fail on an
arbitrary rational. Every numerical result actually returned by an
instruction, however, comes from a normal or subnormal rounding grid or an
explicit range limit. The totality proofs use these cases to recover both
an encoded word and the status that accompanies it for every input pattern.
-/

private theorem encoded_result (f : Format) (z : Bool) (x : Rat) (r : BitVec 32)
    (possible : ∃ fields, encodeFinite f z x = some fields) :
    ∃ result, encode f z x r = some result := by
  obtain ⟨fields, h⟩ := possible
  exact ⟨⟨packFields fields,r⟩,by simp [encode,h]⟩

/-- **Source:** Russinoff §14.3, data and cumulative status result.
**Statement:** Every exact arithmetic value has a result and status after Arm rounding.
**Proof:** Normal and subnormal rounding give representable values. The overflow branches
choose an infinity or the largest finite word, and the flush branch returns a signed zero.
**Formalization:** The proof covers all three data formats, all controls and all incoming flags. -/
theorem finish_total (p : Precision) (r : BitVec 32) (z : Bool) (x : Rat) :
    ∃ result, finish p r z x = some result := by
  unfold finish
  dsimp only
  split
  · exact ⟨_,rfl⟩
  split
  · rename_i tiny
    split
    · exact ⟨_,rfl⟩
    · apply encoded_result
      exact encode_roundDenormal _ _ _ _ tiny
  · rename_i large
    split
    · split <;> split
      all_goals first
        | exact ⟨_,rfl⟩
        | apply encoded_result; first | exact encodeFinite_largest _ _ true | exact encodeFinite_largest _ _ false
    · rename_i within
      apply encoded_result
      have hp : 0 < p.format.precision := by have := p.format.precision_ge; omega
      exact encode_roundPrecision_of_inRange _ _ hp (Nat.le_refl _) _ _ _
        (Rat.not_lt.mp large) (Rat.not_lt.mp within)

/-- **Source:** Russinoff §§14.2–14.3, finite division path.
**Statement:** Finite division with a nonzero divisor and input flushing disabled
passes the exact quotient and the quotient sign to the architectural rounder.
**Proof:** The finite decodings determine the effective kinds and exclude the special branches.
**Formalization:** The output contract includes the rounded data and accumulated FPSCR. -/
theorem binary_div_finite (p : Precision) (r : BitVec 32) (a b : BitVec p.format.width)
    (sa sb : Bool) (x y : Rat) (hf : r.getLsbD 24 = false)
    (ha : decodeFinite (unpackFields a) = some (sa,x))
    (hb : decodeFinite (unpackFields b) = some (sb,y)) (yn : y ≠ 0) :
    binary p .div r a b = finish p r (sa ^^ sb) (x/y) := by
  obtain ⟨sa', ai, asn, aqn⟩ := finite_class a sa x ha
  obtain ⟨sb', bi, bsn, bqn⟩ := finite_class b sb y hb
  have bz : (classOf b == .zero) = false := by
    by_cases hz : classOf b = .zero
    · change classify (unpackFields b) = .zero at hz
      simp only [decodeFinite,hz,Option.some.injEq,Prod.mk.injEq] at hb
      exact False.elim (yn hb.2.symm)
    · simp [hz]
  have flush (w : BitVec p.format.width) : flushInput p r w = (w,r) := by
    unfold flushInput
    rw [hf]
    rfl
  simp [binary, flush, sa', sb', ai, asn, aqn, bi, bsn, bqn, bz, chosenNaN, valueOf, ha, hb] <;>
    cases sb <;> rfl

/-- **Source:** Russinoff §§14.2–14.3, finite square-root path.
**Statement:** A positive encoded operand with input flushing disabled
is evaluated by the chapter's odd root approximation and its final rounder.
**Proof:** The finite decode rules out all special kinds, and the positive value
rules out a negative square-root input and either signed zero.
**Formalization:** The approximation uses two extra bits. -/
theorem squareRoot_finite (p : Precision) (r : BitVec 32) (a : BitVec p.format.width)
    (x : Rat) (xp : 0<x) (hf : r.getLsbD 24 = false)
    (ha : decodeFinite (unpackFields a) = some (false,x)) :
    squareRoot p r a = finish p r false (rootApprox x (p.format.precision+1)) := by
  obtain ⟨sa,ai,asn,aqn⟩ := finite_class a false x ha
  have az : (classOf a == .zero) = false := by
    by_cases hz : classOf a = .zero
    · change classify (unpackFields a) = .zero at hz
      simp only [decodeFinite,hz,Option.some.injEq,Prod.mk.injEq] at ha
      exact False.elim ((Rat.ne_of_gt xp) ha.2.symm)
    · simp [hz]
  have flush : flushInput p r a = (a,r) := by
    unfold flushInput
    rw [hf]
    rfl
  simp [squareRoot,flush,sa,ai,asn,aqn,az,chosenNaN,valueOf,ha]

/-- **Source:** Russinoff §§14.3 and 17.6, rounding on overflow.
**Statement:** Values of the same sign whose magnitudes reach the power above the largest finite binade have identical rounded encodings and FPSCR.
**Proof:** Each magnitude stays above the largest normal after rounding, so both use the same sign-dependent overflow result.
**Formalization:** The result covers all rounding modes and the caller's incoming status flags. -/
theorem finish_big (p : Precision) (r : BitVec 32) (z : Bool) (x y : Rat)
    (px : binaryScale ((p.format.bias : Int)+1) ≤ x.abs)
    (py : binaryScale ((p.format.bias : Int)+1) ≤ y.abs)
    (s : (x < 0) ↔ (y < 0)) :
    finish p r z x = finish p r z y := by
  let f := p.format
  have top : binaryScale (1-(f.bias : Int)) ≤ binaryScale ((f.bias : Int)+1) :=
    binaryScale_le _ _ (by omega)
  have nx : x≠0 := by
    intro h
    subst x
    have pp := binaryScale_pos ((f.bias : Int)+1)
    simp at px
    exact (Rat.not_lt.mpr px) pp
  have ny : y≠0 := by
    intro h
    subst y
    have pp := binaryScale_pos ((f.bias : Int)+1)
    simp at py
    exact (Rat.not_lt.mpr py) pp
  have hp : 0<f.precision := by have := f.precision_ge; omega
  have saturate (u : Rat) (uz : u≠0) (big : binaryScale ((f.bias : Int)+1) ≤ u.abs) :
      maxNormal f < (roundPrecision (roundingMode r) f.precision u).value.abs := by
    have ub := (binaryExponent_bounds u uz).2
    have he : (f.bias : Int)+1 ≤ binaryExponent u := by
      by_cases ok : (f.bias : Int)+1 ≤ binaryExponent u
      · exact ok
      · exact False.elim ((Rat.not_lt.mpr (Rat.le_trans (binaryScale_le _ _ (by omega)) big)) ub)
    exact Std.lt_of_lt_of_le (largestFinite_lt_next f)
      (Rat.le_trans (binaryScale_le _ _ he) (roundPrecision_abs_base _ _ hp _ uz))
  have xb := saturate x nx px
  have yb := saturate y ny py
  have tx : ¬ x.abs < binaryScale (minNormalExponent p.format) := Rat.not_lt.mpr (Rat.le_trans top px)
  have ty : ¬ y.abs < binaryScale (minNormalExponent p.format) := Rat.not_lt.mpr (Rat.le_trans top py)
  dsimp only [f] at xb yb
  simp only [finish,nx,ny,ite_false,tx,ty,xb,yb,ite_true,s]

private theorem finish_small (p : Precision) (r : BitVec 32) (z : Bool) (x y : Rat)
    (nx : x≠0) (ny : y≠0)
    (tx : x.abs < binaryScale (2-(p.format.precision : Int)-p.format.bias)/2)
    (ty : y.abs < binaryScale (2-(p.format.precision : Int)-p.format.bias)/2)
    (s : (x < 0) ↔ (y < 0)) :
    finish p r z x = finish p r z y := by
  let f := p.format
  let step := binaryScale (2-(f.precision : Int)-f.bias)
  have pos : 0<step := binaryScale_pos _
  have half : step/2 ≤ step := by grind
  have bound : step ≤ binaryScale (1-(f.bias : Int)) := by
    have := f.precision_ge
    exact binaryScale_le _ _ (by omega)
  have bx := Std.lt_of_lt_of_le tx (Rat.le_trans half bound)
  have byy := Std.lt_of_lt_of_le ty (Rat.le_trans half bound)
  have grid (t : Rat) : roundDenormal (roundingMode r) f.precision (minNormalExponent f) t =
      roundGrid (roundingMode r) step t := by
    unfold roundDenormal minNormalExponent
    congr 1
    unfold step
    congr 1
    omega
  have e : roundDenormal (roundingMode r) f.precision (minNormalExponent f) x =
      roundDenormal (roundingMode r) f.precision (minNormalExponent f) y := by
    rw [grid,grid,roundGrid_small _ _ _ pos nx tx,roundGrid_small _ _ _ pos ny ty]
    simp only [s]
  have tx' : x.abs < binaryScale (minNormalExponent p.format) := bx
  have ty' : y.abs < binaryScale (minNormalExponent p.format) := byy
  dsimp only [f] at e
  simp only [finish,nx,ny,ite_false,tx',ty',ite_true,s,e]
private theorem nan_clear {f : Format} (r : BitVec 32) (invalid : Bool)
    (inputs : List (BitVec f.width)) (h : chosenNaN r invalid inputs = none) :
    ∀ a ∈ inputs, (classOf a == .signalingNaN) = false ∧ (classOf a == .quietNaN) = false := by
  unfold chosenNaN at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i hs
    split at h
    · contradiction
    · have hq : inputs.find? (fun w => classOf w == .quietNaN) = none := by
        cases hq : inputs.find? (fun w => classOf w == .quietNaN) <;> simp_all
      intro a mem
      exact ⟨Bool.eq_false_iff.mpr (List.find?_eq_none.mp hs a mem),
        Bool.eq_false_iff.mpr (List.find?_eq_none.mp hq a mem)⟩

private theorem finite_operand (p : Precision) (a : BitVec p.format.width)
    (hi : ¬ (classOf a == .infinity) = true)
    (hn : (classOf a == .signalingNaN) = false ∧ (classOf a == .quietNaN) = false) :
    ∃ x, valueOf a = some x := by
  have implicit : p.format.explicit = false := by cases p <;> rfl
  have valid : classify (unpackFields a) ≠ .unsupported := by
    intro bad
    have hh := (classify_unsupported _).mp bad
    rw [implicit] at hh
    exact Bool.false_ne_true hh.1
  change ¬ (classify (unpackFields a) == .infinity) = true at hi
  change (classify (unpackFields a) == .signalingNaN) = false ∧
    (classify (unpackFields a) == .quietNaN) = false at hn
  cases h : classify (unpackFields a) <;>
    simp [h] at hi hn valid <;> (exact ⟨_, by unfold valueOf decodeFinite; rw [h]; rfl⟩)

/-- **Source:** Russinoff §§14.2–14.3, complete scalar arithmetic.
**Statement:** Every AArch32 binary arithmetic instruction returns a data word and status.
**Proof:** The special branches return encoded values directly. Every operand
that remains is finite and the common rounder always encodes its result.
**Formalization:** The theorem includes flushing, every NaN and infinity encoding, and all four operations. -/
theorem binary_total (p : Precision) (op : Binary) (r : BitVec 32) (a b : BitVec p.format.width) :
    ∃ result, binary p op r a b = some result := by
  unfold binary
  generalize flushInput p r a = aStep
  rcases aStep with ⟨a',r'⟩
  dsimp only
  generalize flushInput p r' b = bStep
  rcases bStep with ⟨b',r''⟩
  dsimp only
  split
  · exact ⟨_,rfl⟩
  · rename_i nn
    have hh := nan_clear _ _ _ nn
    have aa := hh a' (by simp)
    have bb := hh b' (by simp)
    cases op <;> dsimp only
    case add =>
      split
      · exact ⟨_,rfl⟩
      · rename_i na
        split
        · exact ⟨_,rfl⟩
        · rename_i nb
          obtain ⟨x,hx⟩ := finite_operand p a' na aa
          obtain ⟨y,hy⟩ := finite_operand p b' nb bb
          rw [hx,hy]
          exact finish_total _ _ _ _
    case sub =>
      split
      · exact ⟨_,rfl⟩
      · rename_i na
        split
        · exact ⟨_,rfl⟩
        · rename_i nb
          obtain ⟨x,hx⟩ := finite_operand p a' na aa
          obtain ⟨y,hy⟩ := finite_operand p b' nb bb
          rw [hx,hy]
          exact finish_total _ _ _ _
    case mul =>
      split
      · exact ⟨_,rfl⟩
      · rename_i nf
        obtain ⟨x,hx⟩ := finite_operand p a' (by simp_all) aa
        obtain ⟨y,hy⟩ := finite_operand p b' (by simp_all) bb
        rw [hx,hy]
        exact finish_total _ _ _ _
    case div =>
      split
      · exact ⟨_,rfl⟩
      · rename_i na
        split
        · exact ⟨_,rfl⟩
        · split
          · exact ⟨_,rfl⟩
          · rename_i nb
            obtain ⟨x,hx⟩ := finite_operand p a' na aa
            obtain ⟨y,hy⟩ := finite_operand p b' nb bb
            rw [hx,hy]
            exact finish_total _ _ _ _

/-- **Source:** Russinoff §§14.2–14.3, square-root instruction.
**Statement:** ARM square root returns a data word and status for every
input encoding and every control setting.
**Proof:** Resolve the invalid, signed-zero, and infinity cases, or
round a value from the Chapter 7 square-root specification.
**Formalization:** No finite-encoding hypothesis is required of the caller. -/
theorem squareRoot_total (p : Precision) (r : BitVec 32) (a : BitVec p.format.width) :
    ∃ result, squareRoot p r a = some result := by
  unfold squareRoot
  generalize flushInput p r a = pair
  rcases pair with ⟨a', r'⟩
  dsimp only
  split
  · exact ⟨_,rfl⟩
  · rename_i nn
    have hn := nan_clear _ _ _ nn a' (by simp)
    split
    · exact ⟨_,rfl⟩
    · rename_i nf
      obtain ⟨x,hx⟩ := finite_operand p a' (by simp_all) hn
      rw [hx]
      exact finish_total _ _ _ _

private theorem scale_positive_unchanged_sign (x : Rat) (a b : Int) :
    x*binaryScale a < 0 ↔ x*binaryScale b < 0 :=
  (Rat.mul_neg_iff_of_pos_right (binaryScale_pos a)).trans
    (Rat.mul_neg_iff_of_pos_right (binaryScale_pos b)).symm

private theorem scaled_finish_double (r : BitVec 32) (s : Bool) (x : Rat) (shift : Int)
    (range : binaryScale (-1074) ≤ x.abs ∧ x.abs < binaryScale 1024) :
    finish .double r s
      (x * binaryScale (if shift < -4096 then -4096 else if 4096 ≤ shift then 4096 else shift)) =
    finish .double r s (x * binaryScale shift) := by
  by_cases lo : shift < -4096
  · rw [ite_eq_left lo]
    have tiny (e : Int) (he : e≤-4096) :
        (x*binaryScale e).abs < binaryScale (2-(doubleFormat.precision : Int)-doubleFormat.bias)/2 := by
      have half : binaryScale (-1074)/2 = binaryScale (-1075) := by
        rw [show (-1075 : Int)=(-1074)+(-1) by omega, binaryScale_add, Rat.div_def]
        rfl
      change (x*binaryScale e).abs < binaryScale (-1074)/2
      rw [half,abs_mul_binaryScale]
      have h := Rat.mul_lt_mul_of_pos_right range.2 (binaryScale_pos e)
      rw [← binaryScale_add] at h
      exact Std.lt_of_lt_of_le h (binaryScale_le _ _ (by omega))
    have nz (e : Int) : x*binaryScale e ≠ 0 := by
      have pos := Rat.mul_pos (Std.lt_of_lt_of_le (binaryScale_pos _) range.1) (binaryScale_pos e)
      intro eq
      rw [← abs_mul_binaryScale,eq] at pos
      simp at pos
    exact finish_small .double r s _ _ (nz _) (nz _) (tiny _ (by omega)) (tiny _ (by omega))
      (scale_positive_unchanged_sign x _ _)
  · rw [ite_eq_right lo]
    by_cases hi : 4096≤shift
    · rw [ite_eq_left hi]
      have big (e : Int) (he : 4096≤e) :
          binaryScale ((doubleFormat.bias : Int)+1) ≤ (x*binaryScale e).abs := by
        change binaryScale 1024 ≤ (x*binaryScale e).abs
        rw [abs_mul_binaryScale]
        have h := Rat.mul_le_mul_of_nonneg_right range.1 (Rat.le_of_lt (binaryScale_pos e))
        rw [← binaryScale_add] at h
        exact Rat.le_trans (binaryScale_le _ _ (by omega)) h
      exact finish_big .double r s _ _ (big _ (by omega)) (big _ hi) (scale_positive_unchanged_sign x _ _)
    · rw [ite_eq_right hi]

/-- **Source:** Russinoff §16.3 and Theorem 16.2, huge scale cases.
**Statement:** Clamping the signed scale to the range from -4096 to 4096
preserves the binary64 data result and every FPSCR bit.
**Proof:** A nonzero finite input lies between one subnormal unit and the next
binade after the largest finite value. The extreme shifts therefore force
either the first rounding interval or the overflow branch. Exceptional
operands are encoded before scaling.
**Formalization:** The comparison includes both rounding directions and output flushing. -/
theorem scale_clamped_double (r : BitVec 32) (a : BitVec doubleFormat.width) (shift : Int) :
    scale .double r a (if shift < -4096 then -4096 else if 4096≤shift then 4096 else shift) =
      scale .double r a shift := by
  unfold scale
  generalize flushInput .double r a = pair
  rcases pair with ⟨a',r'⟩
  dsimp only
  split
  · rfl
  · split
    · rfl
    · unfold valueOf
      cases h : decodeFinite (unpackFields a') with
      | none => rfl
      | some sv =>
        obtain ⟨s,x⟩ := sv
        change finish .double r' (signOf a') (x * binaryScale _) =
          finish .double r' (signOf a') (x * binaryScale shift)
        by_cases hz : x=0
        · simp [hz]
        · apply scaled_finish_double
          exact decodeFinite_magnitude_bounds _ _ _ h hz

private theorem not_invalid {f : Format} (r : BitVec 32) (invalid : Bool) (inputs : List (BitVec f.width))
    (h : chosenNaN r invalid inputs = none) : invalid = false := by
  unfold chosenNaN at h
  dsimp only at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · exact Bool.eq_false_iff.mpr (by assumption)

private theorem productInf_excluded (p : Precision) (b c : BitVec p.format.width)
    (bn : (classOf b == .signalingNaN) = false ∧ (classOf b == .quietNaN) = false)
    (cn : (classOf c == .signalingNaN) = false ∧ (classOf c == .quietNaN) = false)
    (notProductInf : ¬
      ((classOf b == .infinity && (classOf c == .normal || classOf c == .denormal || classOf c == .infinity)) ||
       (classOf c == .infinity && (classOf b == .normal || classOf b == .denormal))) = true)
    (notInvalid : ¬ ((classOf b == .infinity && classOf c == .zero) ||
      (classOf c == .infinity && classOf b == .zero)) = true) :
    (¬ (classOf b == .infinity) = true) ∧ (¬ (classOf c == .infinity) = true) := by
  have imp : p.format.explicit=false := by cases p <;> rfl
  have classes (w : BitVec p.format.width) :
      classOf w ≠ .unsupported ∧ classOf w ≠ .pseudoDenormal := by
    unfold classOf
    constructor
    · intro h
      have ne := (classify_unsupported _).mp h
      simp [imp] at ne
    · exact classify_ne_pseudo_of_implicit _ imp
  have bv := classes b
  have cv := classes c
  cases hb : classOf b <;> cases hc : classOf c <;>
    simp_all

/-- **Source:** Russinoff §§14.2–14.3, fused multiply-add.
**Statement:** Every scalar Arm fused instruction returns data and accumulated status.
**Proof:** An earlier branch handles an infinity, NaN or invalid product. For
three finite operands the common rounder produces an encoding after the exact fused computation.
**Formalization:** The result is total even for a quiet NaN addend and a zero times infinity product. -/
theorem fused_total (p : Precision) (r : BitVec 32) (a b c : BitVec p.format.width) :
    ∃ result, fused p r a b c = some result := by
  unfold fused
  generalize flushInput p r a = aStep
  rcases aStep with ⟨a',r'⟩
  dsimp only
  generalize flushInput p r' b = bStep
  rcases bStep with ⟨b',r''⟩
  dsimp only
  generalize flushInput p r'' c = cStep
  rcases cStep with ⟨c',r'''⟩
  dsimp only
  split
  · exact ⟨_,rfl⟩
  · rename_i noneNaN
    have clean := nan_clear _ _ _ noneNaN
    have ha := clean a' (by simp)
    have hb := clean b' (by simp)
    have hc := clean c' (by simp)
    have ok := not_invalid _ _ _ noneNaN
    have np : ¬ ((classOf b' == .infinity && classOf c' == .zero) ||
        (classOf c' == .infinity && classOf b' == .zero)) = true := by
      intro yes
      rw [yes] at ok
      simp at ok
    split
    · exact ⟨_,rfl⟩
    · rename_i nf
      split
      · exact ⟨_,rfl⟩
      · rename_i ni
        obtain ⟨bInf,cInf⟩ := productInf_excluded p b' c' hb hc nf np
        obtain ⟨x,hx⟩ := finite_operand p a' ni ha
        obtain ⟨y,hy⟩ := finite_operand p b' bInf hb
        obtain ⟨z,hz⟩ := finite_operand p c' cInf hc
        rw [hx,hy,hz]
        exact finish_total _ _ _ _

/-- **Source:** Russinoff §14.3, finite normal result.
**Statement:** When an exact result and its rounded value are in the normal
path, that rounded value determines both the data field and inexactness.
**Proof:** Apply the ordinary branch of the architectural rounder.
**Formalization:** This form accepts a separately computed rounded value. -/
theorem finish_normal (p : Precision) (r : BitVec 32) (z : Bool) (x : Rat) (out : Rounded)
    (nx : x ≠ 0) (low : binaryScale (minNormalExponent p.format) ≤ x.abs)
    (same : roundPrecision (roundingMode r) p.format.precision x = out)
    (high : out.value.abs ≤ maxNormal p.format) :
    finish p r z x = (encodeFinite p.format (decide (x<0)) out.value).map fun fields =>
      ⟨packFields fields, if out.inexact then r ||| BitVec.ofNat 32 16 else r⟩ := by
  simp [finish,nx,Rat.not_lt.mpr low,same,Rat.not_lt.mpr high,encode,flags]
/-!
## Choosing the positive finite square-root datapath

A numerical square-root unit needs a positive finite input. The dispatch
here gives the unit that narrower problem while keeping its caller defined
for every source word. It handles signed zero, positive infinity, NaNs and
invalid negative operands, taking input flushing into account. When the
datapath does run, it receives the effective operand and the status already
accumulated while preparing it.
-/

/-- **Source:** Russinoff §§14.2–14.3 and 20.3, Theorem 20.1.
**Definition:** Use a separate kernel on positive finite decodes and the common Arm special-case policy.
**Rationale:** Several verified datapaths can share the same operand and status handling.
**Formalization:** The callback receives the effective encoded operand, current FPSCR, and exact value. -/
def squareRootUsing (p : Precision) (r : BitVec 32) (a : BitVec p.format.width)
    (kernel : BitVec 32 → BitVec p.format.width → Rat → Option (Result p.format)) :
    Option (Result p.format) :=
  let (a,r) := flushInput p r a
  let cls := classOf a
  match chosenNaN r (signOf a && cls != .zero && cls != .quietNaN) [a] with
  | some result => some result
  | none =>
    if cls == .zero || cls == .infinity then some ⟨a,r⟩
    else match decodeFinite (unpackFields a) with
    | some (sign,x) =>
      if sign = false ∧ 0 < x then kernel r a x
      else finish p r false (rootApprox x (p.format.precision+1))
    | none => none

/-- **Source:** Russinoff §§14.2–14.3 and 20.3, Theorem 20.1.
**Statement:** Agreement on every positive finite decode suffices for agreement
with the architectural square-root result and cumulative status on every input.
**Proof:** Split the shared input dispatch and apply the callback theorem in its
arithmetic branch.
**Formalization:** Signed zero and infinity retain their shared encodings and all
exceptions originate in the common dispatch and final result stage. -/
theorem squareRootUsing_correct (p : Precision) (r : BitVec 32) (a : BitVec p.format.width)
    (kernel : BitVec 32 → BitVec p.format.width → Rat → Option (Result p.format))
    (correct : ∀ r' a' x, decodeFinite (unpackFields a') = some (false,x) → 0 < x →
      kernel r' a' x = finish p r' false (rootApprox x (p.format.precision+1))) :
    squareRootUsing p r a kernel = squareRoot p r a := by
  unfold squareRootUsing squareRoot
  generalize flushInput p r a = flushed
  obtain ⟨a',r'⟩ := flushed
  dsimp only
  split
  · rfl
  · split
    · rfl
    · unfold valueOf
      split
      · rename_i sign x h
        rw [h]
        dsimp only [Option.map,Option.bind]
        split
        · rename_i pos
          exact correct r' a' x (pos.1 ▸ h) pos.2
        · rfl
      · rename_i h
        rw [h]
        rfl

end FormalArithmetic.ISA.Arm
