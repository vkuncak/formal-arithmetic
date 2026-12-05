import FormalArithmetic.ISA.X87
import FormalArithmetic.ISA.SSEEncoding

/-!
# Materializing the x87 register write

An unmasked range exception gives the trap handler a concrete 80-bit word
to inspect. For example, divide the smallest positive extended normal by 2
at full precision with underflow unmasked. The exact result has exponent
$-16383$. Adding 24576 gives exponent 8193, with biased exponent field
`0x6000`. The significand is still exactly 1. The status sets UE (underflow),
ES (exception summary) and B (busy), and leaves PE and C1 clear. The
raw-word example below uses an extended operand and a single-precision
memory divisor.

Two representation facts make the register write possible. Extended storage
can hold any of the 24-, 53- or 64-bit significands chosen by precision
control, and exponent wrapping leaves those significant bits intact.
A reserved precision control and an inhibited write have different
interfaces. With a supported precision, even a suppressed destination
comes with a status word that software can inspect.
-/

namespace FormalArithmetic.ISA.X87
open FormalArithmetic.Float
open FormalArithmetic.ISA.SSE (Value)

private theorem legal_precision {fcw : BitVec 16} {p : Nat} (pc : precision fcw = some p) :
    0 < p ∧ p ≤ extendedFormat.precision := by
  unfold precision at pc
  split at pc <;> simp_all [extendedFormat] <;> omega

private theorem largeWrapLower :
    binaryScale (1 - (extendedFormat.bias : Int)) ≤ SSE.maxNormal extendedFormat * binaryScale (-24576) := by
  decide +kernel

private theorem smallWrapUpper :
    binaryScale (1 - (extendedFormat.bias : Int)) * binaryScale 24576 ≤ SSE.maxNormal extendedFormat := by
  decide +kernel

/-- **Source:** Chapter 13, §13.5.
**Statement:** With valid precision control, every proposed finite-arithmetic destination fits the extended register, including an unmasked range exception's shifted result.
**Proof:** A power-of-two shift preserves significand exactness. Compare the shifted magnitude with the normal bounds, then apply the normal encoder or the specified infinity or zero fallback. Gradual underflow uses the extended denormal grid.
**Formalization:** The result's precision may be smaller than the storage precision. -/
theorem postFinite_encodes (fcw : BitVec 16) (p : Nat) (u : Rat) (pc : precision fcw = some p) :
    (postFinite fcw p u).1.encode.isSome := by
  obtain ⟨hp, wide⟩ := legal_precision pc
  let mode := SSE.roundingMode (fcw.extractLsb' 10 2)
  let r := (roundPrecision mode p u).value
  let min := binaryScale (1 - (extendedFormat.bias : Int))
  let max := SSE.maxNormal extendedFormat
  have exactness : precisionExact r extendedFormat.precision :=
    precisionExact_mono _ wide (FormalArithmetic.Div.roundPrecision_output_exact _ _ hp u)
  have rangeEnc (x : Rat) (ex : precisionExact x extendedFormat.precision) (low : min ≤ x.abs) (hi : x.abs ≤ max) :
      (Value.finite (f := extendedFormat) (decide (u<0)) x).encode.isSome := by
    apply SSE.finite_word
    apply encodeFinite_of_normalRange _ _ _ ex low
    rwa [← SSE.maxNormal_eq_largestFinite]
  by_cases high : max < r.abs
  · by_cases om : fcw.getLsbD 3 = false
    · by_cases huge : max < (r * binaryScale (-24576)).abs
      · simp only [postFinite, high, decide_true, om, Bool.not_false, Bool.and_self, ite_true, huge, Value.encode,
          Option.isSome_some, r, mode, max]
      · have low : min ≤ (r * binaryScale (-24576)).abs := by
          rw [abs_mul_binaryScale]
          exact Rat.le_trans largeWrapLower (Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt high) (Rat.le_of_lt (binaryScale_pos _)))
        simpa only [postFinite, high, decide_true, om, Bool.not_false, Bool.and_self, ite_true,
          huge, ite_false, r, mode, max] using
          rangeEnc _ (precisionExact_scale _ _ exactness _) low (Rat.not_lt.mp huge)
    · have notTiny : ¬ r.abs < min := by
        have order : min ≤ max := by decide +kernel
        exact Rat.not_lt.mpr (Rat.le_trans order (Rat.le_of_lt high))
      have om' : fcw.getLsbD 3 = true := by cases h : fcw.getLsbD 3 <;> simp_all
      simp only [postFinite, high, decide_true, om', Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ite_false, notTiny, decide_false, Bool.false_and, SSE.postFinite, ite_true, r, mode, min, max]
      exact SSE.overflow_encodes _ _ _
  by_cases tiny : r.abs < min
  · by_cases um : fcw.getLsbD 4 = false
    · by_cases small : (r * binaryScale 24576).abs < min
      · simp only [postFinite, high, decide_false, Bool.false_and, Bool.false_eq_true, ite_false,
          tiny, decide_true, um, Bool.not_false, Bool.and_self, ite_true, small, r, mode, min, max]
        exact SSE.finite_word ⟨_,encodeFinite_zero _ _⟩
      · have hi : (r * binaryScale 24576).abs ≤ max := by
          rw [abs_mul_binaryScale]
          exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt tiny) (Rat.le_of_lt (binaryScale_pos _))) smallWrapUpper
        simpa only [postFinite, high, decide_false, Bool.false_and, Bool.false_eq_true, ite_false,
          tiny, decide_true, um, Bool.not_false, Bool.and_self, ite_true, small, r, mode, min, max] using
          rangeEnc _ (precisionExact_scale _ _ exactness _) (Rat.not_lt.mp small) hi
    · have um' : fcw.getLsbD 4 = true := by cases h : fcw.getLsbD 4 <;> simp_all
      simp only [postFinite, high, decide_false, Bool.false_and, Bool.false_eq_true, ite_false,
        tiny, decide_true, um', Bool.not_true, Bool.and_false, ite_true, r, mode, min, max]
      exact SSE.finite_word (encode_roundDenormal _ _ _ _ (SSE.tiny_input hp tiny))
  · simpa only [postFinite, high, decide_false, Bool.false_and, Bool.false_eq_true, ite_false,
      tiny, SSE.postFinite, r, mode, min, max] using
      rangeEnc r exactness (Rat.not_lt.mp tiny) (Rat.not_lt.mp high)

/-- **Source:** Chapter 13, §§13.3–13.5.
**Definition:** Preserve write suppression or encode an enabled x87 result into its 80-bit destination.
**Rationale:** The status word is architecturally returned on either kind of outcome.
**Formalization:** The outer option tracks the finite encoder check. An inner empty option denotes a suppressed register write. -/
def materialize (res : BitVec 16 × Option (Value extendedFormat)) : Option (BitVec 16 × Option (BitVec 80)) :=
  match res.2 with
  | none => some (res.1, none)
  | some v => v.encode.map (fun word => (res.1, some word))

/-- **Source:** Chapter 13, §§13.3–13.5.
**Statement:** Materializing an enabled numerical destination preserves both its status and its exact decoded value, including the sign of zero.
**Proof:** Use the field encoder's soundness theorem at the destination format.
**Formalization:** This connects raw data-register bits to the previously defined arithmetic result. -/
theorem materialize_finite_sound (s : BitVec 16) (neg : Bool) (v : Rat) (out : BitVec 16) (w : BitVec 80)
    (h : materialize (s, some (.finite neg v)) = some (out, some w)) :
    out = s ∧ decodeFinite (unpackFields (f := extendedFormat) w) =
      some ((if v = 0 then neg else decide (v < 0)), v) := by
  cases he : (Value.finite (f := extendedFormat) neg v).encode with
  | none =>
    simp [materialize, he] at h
    contradiction
  | some word =>
    simp [materialize, he] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl, SSE.Value.encode_sound _ _ _ he⟩

private theorem write_ready (fcw fsw : BitVec 16) (pre post : BitVec 6) (c1 : Bool) (v : Value extendedFormat)
    (enc : v.encode.isSome) :
    (materialize (writeback fcw fsw pre post c1 v)).isSome := by
  unfold writeback
  split
  · rfl
  · cases h : v.encode with
    | none => simp [h] at enc
    | some w =>
      simp [materialize, h]
      rfl


private def viable (res : Option (BitVec 16 × Option (Value extendedFormat))) : Prop :=
  (res.bind materialize).isSome

private theorem bits_ready (fcw fsw : BitVec 16) (pre post : BitVec 6) (c1 : Bool) (v : BitVec extendedFormat.width) :
    viable (some (writeback fcw fsw pre post c1 (.bits v))) :=
  write_ready _ _ _ _ _ _ rfl

private theorem zero_ready (fcw fsw : BitVec 16) (pre post : BitVec 6) (c1 s : Bool) :
    viable (some (writeback fcw fsw pre post c1 (.finite s 0))) :=
  write_ready _ _ _ _ _ _ (SSE.finite_word ⟨_,encodeFinite_zero _ _⟩)

private theorem rounded_ready (fcw fsw : BitVec 16) (pre : BitVec 6) (u : Rat) (p : Nat)
    (pc : precision fcw = some p) :
    let t := postFinite fcw p u
    viable (some (writeback fcw fsw pre t.2.1 t.2.2 t.1)) :=
  write_ready _ _ _ _ _ _ (postFinite_encodes fcw p u pc)

/-- **Source:** Chapter 13, §§13.1–13.5.
**Definition:** Execute an x87 binary operation on raw operands into the status and optional 80-bit register write.
**Rationale:** Memory and register operands can have different formats.
**Formalization:** A reserved precision control is reported by the outer option. A pre-computation trap is represented by a present status and absent register write. -/
def binaryRegister (f g : Format) (op : SSE.BinaryOp) (fcw fsw : BitVec 16)
    (a : BitVec f.width) (b : BitVec g.width) : Option (BitVec 16 × Option (BitVec 80)) :=
  (binary op fcw fsw (unpackFields a) (unpackFields b)).bind materialize

/-- **Source:** Chapter 13, §§13.1–13.5.
**Statement:** Raw binary arithmetic produces a status and either an encoded write or an architectural write suppression exactly for the supported precision settings.
**Proof:** Every accepted input class selects a known special encoding or the proved finite arithmetic encoder, including trap-handler scaling.
**Formalization:** All operand bit patterns, both input formats, incoming flags, mask bits, and all four binary operations are covered. -/
theorem binaryRegister_iff (f g : Format) (op : SSE.BinaryOp) (fcw fsw : BitVec 16)
    (a : BitVec f.width) (b : BitVec g.width) :
    (binaryRegister f g op fcw fsw a b).isSome = (precision fcw).isSome := by
  cases pc : precision fcw with
  | none => simp [binaryRegister, binary, pc]
  | some p =>
    change viable (binary op fcw fsw (unpackFields a) (unpackFields b))
    unfold binary
    rw [pc]
    dsimp only [Bind.bind, Option.bind_some, Option.pure_def]
    repeat' first | with_reducible apply bits_ready | with_reducible apply zero_ready |
      with_reducible exact rounded_ready _ _ _ _ _ pc | split

/-- **Source:** Chapter 13, §§13.1–13.5.
**Definition:** Execute square root to an optional architectural 80-bit write and status word.
**Rationale:** Apply the same encoding and writeback boundary as binary arithmetic.
**Formalization:** The input word supplies the original operand class, including pseudo-denormals in extended format. -/
def sqrtRegister (f : Format) (fcw fsw : BitVec 16) (a : BitVec f.width) :
    Option (BitVec 16 × Option (BitVec 80)) :=
  (sqrt fcw fsw (unpackFields a)).bind materialize

/-- **Source:** Chapter 13, §§13.1–13.5.
**Statement:** A raw x87 square-root instruction returns the complete architectural outcome for every supported precision setting and every input word.
**Proof:** Check the special paths and use the extended rounding encoder on the 66-bit guarded root.
**Formalization:** Reserved precision remains explicit. Signaling NaNs and negative operands follow the masked or unmasked invalid behavior. -/
theorem sqrtRegister_iff (f : Format) (fcw fsw : BitVec 16) (a : BitVec f.width) :
    (sqrtRegister f fcw fsw a).isSome = (precision fcw).isSome := by
  cases pc : precision fcw with
  | none => simp [sqrtRegister, sqrt, pc]
  | some p =>
    change viable (sqrt fcw fsw (unpackFields a))
    unfold sqrt
    rw [pc]
    dsimp only [Bind.bind, Option.bind_some, Option.pure_def]
    repeat' first | with_reducible apply bits_ready | with_reducible apply zero_ready |
      with_reducible exact rounded_ready _ _ _ _ _ pc | split

-- Divide the smallest EP normal by two with underflow unmasked.
example : binaryRegister extendedFormat singleFormat .div 0x0300 0
    0x00018000000000000000 0x40000000 = some (0x8090, some 0x60008000000000000000) := by decide +kernel

-- A reserved PC prevents arithmetic. A valid PC with an unmasked invalid
-- operand instead returns a status word with an inhibited write.
example : sqrtRegister singleFormat 0x0100 0 0xbf800000 = none := by decide +kernel
example : sqrtRegister singleFormat 0x0300 0 0xbf800000 = some (0x8081, none) := by decide +kernel

end FormalArithmetic.ISA.X87
