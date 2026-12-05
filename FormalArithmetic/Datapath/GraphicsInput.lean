import FormalArithmetic.Datapath.GraphicsFMA

/-!
# Encoded graphics FMA inputs and scale control

A graphics shader can request a power-of-two scale on the fused result
$(ab+c)2^d$. A tiny addend can then affect a perfectly ordinary output.
The example below takes the smallest positive binary32 number and makes
its contribution visible in the final significand. To track that
contribution, decode each finite input as a signed 24-bit coefficient
times a power of two. A normal number restores the hidden bit and has
low-bit weight $2^{e-150}$ for stored exponent $e$. A subnormal uses
its fraction directly at weight $2^{-149}$. Keeping the sign separately
also distinguishes the two encodings of zero.

The scale mux in §22.3 serves finite nonzero multiplicands and a
subnormal addend. It uses the two *stored* exponent fields, whose sum
must lie in $[64,256)$. With scaling enabled and a requested shift at
least 16, the mux lifts both exact addends by 128 and compensates in
the external shift. The source saturates the shift sent to the adder
at 511 for requests at least 512, even on the lift branch. Without the
lift it also clamps requests below −512. Disabling the scale operation
selects shift zero and bypasses the lift.
-/

namespace FormalArithmetic.Datapath

open FormalArithmetic.Float

/-- **Source:** Russinoff, §22.2, Lemma 22.1 and Chapter 5, §5.2–3.
**Definition:** A finite binary32 operand's sign, coefficient and low-bit exponent.
**Rationale:** These values provide the exact inputs to the widened significand multiplication.
**Formalization:** The coefficient contains the hidden bit when the operand is normal. -/
structure GraphicsInput where
  /-- The encoded sign, including for zero. -/
  negative : Bool
  /-- The unsigned significand with 24 positions. -/
  coefficient : BitVec 24
  /-- The power of two of the least significant coefficient bit. -/
  exponent : Int
  deriving Repr

/-- **Source:** Russinoff, §22.2, Lemma 22.1.
**Definition:** Interpret the sign and coefficient at the operand's binary weight.
**Rationale:** The decoded value is exact before any rounding.
**Formalization:** Reuse the existing graphics operand semantics. -/
def GraphicsInput.value (x : GraphicsInput) : Rat :=
  (graphicsOperand x.coefficient x.negative x.exponent).value

private def coefficient24 (fraction : Nat) (leading : Bool) : BitVec 24 :=
  BitVec.ofNat 24 (fraction + if leading then 2 ^ 23 else 0)

/-- **Source:** Russinoff, §§22.1–22.2 and Chapter 5, §5.2–3.
**Definition:** Decode the finite cases of the binary32 operand fields.
**Rationale:** A nonzero exponent restores the hidden bit. A zero exponent uses the subnormal grid.
**Formalization:** The finite entry point returns `none` on infinity and NaN encodings. -/
def decodeGraphicsInput (fields : Fields singleFormat) : Option GraphicsInput :=
  match classify fields with
  | .zero => some ⟨fields.negative, 0, -149⟩
  | .denormal => some ⟨fields.negative, coefficient24 fields.significand.toNat false, -149⟩
  | .normal => some ⟨fields.negative, coefficient24 fields.significand.toNat true,
      (fields.exponent.toNat : Int) - 150⟩
  | _ => none

private theorem coefficientValue (fraction : Nat) (leading : Bool) (fit : fraction < 2 ^ 23) :
    (coefficient24 fraction leading).toNat = fraction + (if leading then 2 ^ 23 else 0) := by
  rw [coefficient24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  cases leading <;> simp <;> omega

/-- **Source:** Russinoff, §22.2, Lemma 22.1 and Chapter 5, §§5.2–5.3.
**Statement:** The graphics coefficient decode agrees with the Chapter 5 finite decode.
**Proof:** For normals insert the hidden bit, and use the fixed step for subnormals.
**Formalization:** The sign remains part of the decoded pair for both zero encodings. -/
theorem decodeGraphicsInput_agrees (fields : Fields singleFormat) :
    decodeFinite fields = (decodeGraphicsInput fields).map (fun x => (x.negative, x.value)) := by
  cases hc : classify fields <;> simp only [decodeFinite, decodeGraphicsInput, hc, Option.map_some,
    Option.map_none]
  · cases fields.negative <;> simp [GraphicsInput.value, graphicsOperand, Dyadic.value]
  · change some (fields.negative,
      if fields.negative then -((fields.significand.toNat : Rat) * binaryScale (-149))
      else (fields.significand.toNat : Rat) * binaryScale (-149)) = _
    simp only [GraphicsInput.value, graphicsOperand, Dyadic.value]
    rw [coefficientValue _ false fields.significand.isLt]
    cases fields.negative <;> simp [Rat.intCast_neg, Rat.neg_mul] <;> rfl
  · have implicitLeading : singleFormat.explicit = false := rfl
    simp only [classify, implicitLeading, Bool.false_and, Bool.false_eq_true, ite_false] at hc
    split at hc <;> split at hc <;> try contradiction
    split at hc <;> try contradiction
    split at hc <;> contradiction
  · change some (fields.negative,
      if fields.negative then -(((2 ^ 23 + (fields.significand.setWidth 23).toNat : Nat) : Rat) *
        binaryScale ((fields.exponent.toNat : Int) - 127 + 1 - 24))
      else ((2 ^ 23 + (fields.significand.setWidth 23).toNat : Nat) : Rat) *
        binaryScale ((fields.exponent.toNat : Int) - 127 + 1 - 24)) = _
    have fracSame : fields.significand.setWidth 23 = fields.significand := by
      change fields.significand.setWidth singleFormat.significandWidth = fields.significand
      exact BitVec.setWidth_eq _
    rw [fracSame, show (fields.exponent.toNat : Int) - 127 + 1 - 24 =
      (fields.exponent.toNat : Int) - 150 by omega, Nat.add_comm (2 ^ 23)]
    simp only [GraphicsInput.value, graphicsOperand, Dyadic.value]
    rw [coefficientValue _ true fields.significand.isLt]
    cases fields.negative <;> simp [Rat.intCast_neg, Rat.neg_mul] <;> rfl

/-!
## The scale controls

The adder receives the post-lift shift. To compare with the arithmetic
before lifting, add the lift's 128 back to that shift. Within the
unsaturated range, this gives the requested signed shift directly.
The exact dyadic rescaling theorem then cancels the lift.
-/

/-- **Source:** Russinoff, §22.3, the outputs of `scale128`.
**Definition:** The common-lift selection and the signed scale sent to the adder.
**Rationale:** A lifted operand pair and its compensated scale are chosen together.
**Formalization:** Store the signed ten-bit scale as an integer in the source range. -/
structure GraphicsScale where
  /-- Whether the two addends use their lifted exponents. -/
  lift : Bool
  /-- The compensated or saturated shift after the lift decision. -/
  afterLift : Int
  deriving Repr

private def finiteNonzero (fields : Fields singleFormat) : Bool :=
  fields.exponent != 255 && (fields.exponent != 0 || fields.significand != 0)

private def chooseLift (a b c : Fields singleFormat) (requested : Int) : Bool :=
  let rawExponentSum := a.exponent.toNat + b.exponent.toNat
  finiteNonzero a && finiteNonzero b && (c.exponent == 0) && (c.significand != 0) &&
    decide (64 ≤ rawExponentSum ∧ rawExponentSum < 256 ∧ 16 ≤ requested)

/-- **Source:** Russinoff, §22.3, `scale128` and the enable in `fma32`.
**Definition:** Select the common lift and compute the shift sent to the adder.
**Rationale:** Protect cancellation for a denormal addend while retaining the ten-bit shift range.
**Formalization:** The upper saturation applies to either lift choice. The lower saturation
is unreachable when lifting because that choice requires a positive requested shift. -/
def graphicsScaleControl (enabled : Bool) (requested : Int) (a b c : Fields singleFormat) :
    GraphicsScale :=
  if enabled then
    let lift := chooseLift a b c requested
    let afterLift := if 511 < requested then 511
      else if lift then requested - 128 else max (-512) requested
    ⟨lift, afterLift⟩
  else ⟨false, 0⟩

/-- **Source:** Russinoff, §22.3, Lemmas 22.2–22.4.
**Definition:** The total shift relative to the operands before the lift.
**Rationale:** Restoring the common lift cancels the adder's compensating subtraction.
**Formalization:** Add 128 precisely when the lift is enabled. -/
def GraphicsScale.effective (control : GraphicsScale) : Int :=
  control.afterLift + if control.lift then 128 else 0

/-- **Source:** Russinoff, §22.3, the signed ten-bit `scale128` output.
**Statement:** The adder's scale is always within the source's signed ten-bit range.
**Proof:** The saturating branches are bounded, and the lift is taken only for requests at least 16.
**Formalization:** The result is an integer, so the theorem certifies its fit in ten bits. -/
theorem graphicsScaleControl_fits (enabled : Bool) (requested : Int) (a b c : Fields singleFormat) :
    -512 ≤ (graphicsScaleControl enabled requested a b c).afterLift ∧
      (graphicsScaleControl enabled requested a b c).afterLift ≤ 511 := by
  cases enabled
  · change -512 ≤ (0 : Int) ∧ (0 : Int) ≤ 511
    decide
  · unfold graphicsScaleControl
    simp only [ite_true]
    split
    · decide
    · split
      · rename_i lifted
        have guards := lifted
        simp only [chooseLift, Bool.and_eq_true, decide_eq_true_eq] at guards
        omega
      · omega

/-- **Source:** Russinoff, §22.3, Lemma 22.4(c).
**Statement:** Without saturation, the total shift is the requested shift for enabled operations,
and is zero for disabled operations.
**Proof:** In the lift case, adding the common 128 cancels the compensating subtraction.
**Formalization:** The range hypothesis matters only when scaling is enabled. -/
theorem graphicsScaleControl_unsaturated (enabled : Bool) (requested : Int)
    (a b c : Fields singleFormat) (within : enabled = true → -512 ≤ requested ∧ requested ≤ 511) :
    (graphicsScaleControl enabled requested a b c).effective = if enabled then requested else 0 := by
  cases enabled
  · rfl
  · obtain ⟨low, high⟩ := within rfl
    unfold graphicsScaleControl GraphicsScale.effective
    simp only [ite_true, ite_eq_right (show ¬511 < requested by omega)]
    cases chooseLift a b c requested <;> simp <;> omega

/-- **Source:** Russinoff, §22.3, the normalization guard in `scale128`.
**Statement:** A normal addend disables the common 128-position lift.
**Proof:** A normal encoding has a nonzero exponent, while the lift requires zero.
**Formalization:** This applies to either state of the scale enable. -/
theorem graphicsScaleControl_normal_addend (enabled : Bool) (requested : Int)
    (a b c : Fields singleFormat) (normal : classify c = .normal) :
    (graphicsScaleControl enabled requested a b c).lift = false := by
  have nonzero : c.exponent ≠ 0#singleFormat.exponentWidth := by
    intro hz
    have he : c.exponent = 0 := hz
    simp only [classify, he, ite_true, show singleFormat.explicit = false by rfl,
      Bool.false_and, Bool.false_eq_true, ite_false] at normal
    split at normal <;> contradiction
  have noLift : chooseLift a b c requested = false := by
    simp [chooseLift, nonzero]
  cases enabled
  · rfl
  · simp only [graphicsScaleControl, ite_true, noLift]

/-- **Source:** Russinoff, §22.3, Lemma 22.4(a) and the companion `scale128`.
**Statement:** A saturated positive request retains an effective scale of at least 511.
**Proof:** The transmitted shift saturates to 511 whether or not the operand lift is selected.
**Formalization:** The effective scale includes the common lift. -/
theorem graphicsScaleControl_above (requested : Int) (a b c : Fields singleFormat)
    (above : 511 < requested) :
    511 ≤ (graphicsScaleControl true requested a b c).effective := by
  unfold graphicsScaleControl GraphicsScale.effective
  simp only [ite_true, above]
  split <;> omega

/-- **Source:** Russinoff, §22.3, Lemma 22.4(b) and the companion `scale128`.
**Statement:** A saturated negative request gives effective scale −512.
**Proof:** A negative shift cannot satisfy the lift threshold of 16.
**Formalization:** Both the transmitted and effective shift therefore agree. -/
theorem graphicsScaleControl_below (requested : Int) (a b c : Fields singleFormat)
    (below : requested < -512) :
    (graphicsScaleControl true requested a b c).effective = -512 := by
  have disabled : chooseLift a b c requested = false := by
    simp [chooseLift, show ¬16 ≤ requested by omega]
  unfold graphicsScaleControl GraphicsScale.effective
  simp only [ite_true, show ¬511 < requested by omega, ite_false, disabled, Bool.false_eq_true]
  omega

/-- **Source:** Russinoff, §§22.1–22.3, the finite path of `fma32`.
**Definition:** Decode the encoded operands, apply the scale controls, and run the graphics FMA.
**Rationale:** The bit-level scale mux and exact fused sum use the same lift choice.
**Formalization:** The 32-bit shift control is interpreted as two's complement.
The common lift is passed to the exact dyadic stage. -/
def graphicsFMAWords (mode : Fin 6) (enabled : Bool) (a b c d : BitVec 32) : Option (BitVec 32) := do
  let af := unpackFields (f := singleFormat) a
  let bf := unpackFields (f := singleFormat) b
  let cf := unpackFields (f := singleFormat) c
  let x ← decodeGraphicsInput af
  let y ← decodeGraphicsInput bf
  let z ← decodeGraphicsInput cf
  let control := graphicsScaleControl enabled d.toInt af bf cf
  graphicsFMA mode x.coefficient y.coefficient z.coefficient x.negative y.negative z.negative
    x.exponent y.exponent z.exponent control.effective control.lift

/-- **Source:** Russinoff, §22.1 and §22.3, Lemma 22.4(c).
**Statement:** The finite encoded-input wrapper rounds the single exact scaled sum when the
enabled shift is in range.
**Proof:** Compare operand decodes, then apply exact product and common-lift correctness.
**Formalization:** The right-hand side uses the Chapter 5 decoding and ordinary multiplication of rationals. -/
theorem graphicsFMAWords_correct (mode : Fin 6) (enabled : Bool) (a b c d : BitVec 32)
    (within : enabled = true → -512 ≤ d.toInt ∧ d.toInt ≤ 511) :
    graphicsFMAWords mode enabled a b c d = (do
      let (sa, av) ← decodeFinite (unpackFields (f := singleFormat) a)
      let (sb, bv) ← decodeFinite (unpackFields (f := singleFormat) b)
      let (sc, cv) ← decodeFinite (unpackFields (f := singleFormat) c)
      let r := graphicsRoundingMode mode
      let negativeZero := if (sa ^^ sb) == sc then sc else r == .towardNegative
      graphicsRound r negativeZero ((av * bv + cv) * binaryScale (if enabled then d.toInt else 0))) := by
  simp only [graphicsFMAWords]
  rw [decodeGraphicsInput_agrees, decodeGraphicsInput_agrees, decodeGraphicsInput_agrees]
  cases decodeGraphicsInput (unpackFields (f := singleFormat) a) with
  | none => rfl
  | some x =>
    cases decodeGraphicsInput (unpackFields (f := singleFormat) b) with
    | none => rfl
    | some y =>
      cases decodeGraphicsInput (unpackFields (f := singleFormat) c) with
      | none => rfl
      | some z =>
        change graphicsFMA mode _ _ _ _ _ _ _ _ _ _ _ = _
        rw [graphicsFMA_correct, graphicsScaleControl_unsaturated _ _ _ _ _ within]
        rfl

/-!
## Work through a lift

The bits `0x20000000` encode $2^{-63}$. Use that word for both
multiplicands and the smallest positive subnormal, `0x00000001`,
as the addend. The stored exponents of the multiplicands are
both 64. With requested shift 128 the lift is enabled and the
compensated shift is zero. The scaled sum is
$2^{128}(2^{-126}+2^{-149})=4+2^{-21}$, whose binary32 encoding is
`0x40800001`.

```lean
import FormalArithmetic.Datapath.GraphicsInput
open FormalArithmetic.Datapath FormalArithmetic.Float

def graphicsExampleNormal := unpackFields (f := singleFormat) (0x20000000 : BitVec 32)
def graphicsExampleTiny := unpackFields (f := singleFormat) (1 : BitVec 32)
#eval graphicsScaleControl true 128 graphicsExampleNormal graphicsExampleNormal graphicsExampleTiny
#eval graphicsFMAWords ⟨3, by decide⟩ true 0x20000000 0x20000000 1 128
```

The encoded-input theorem here uses equality of the exact scaled
values for enabled requests from −512 to 511 and all disabled
requests. The saturation proof in the companion module uses equality
of the rounded encodings when those exact values differ.
-/

end FormalArithmetic.Datapath
