import FormalArithmetic.Datapath.Add64
import FormalArithmetic.Add.ParallelPrefix
import FormalArithmetic.Add.UnorderedLZA

/-!
# Graphics FMA and common rescaling

The position of the rounding step changes what this instruction can
compute. Take $a=b=2^{-126}$, the smallest normal binary32 number, and
$c=0$. Their product $2^{-252}$ would round to zero in binary32 under
nearest-even. With a scale of $+126$ applied before rounding, the exact
value $2^{126}(ab+c)$ is $2^{-126}$ and fits in binary32. The output
depends on bits an ordinary multiply would have discarded.

Chapter 22 combines a 24-by-24 product with one addend and can apply this
power-of-two scale to the exact sum. When a subnormal addend could cause a
cancellation followed by a large positive scale, the datapath moves
the product and addend to a higher binade together. Increasing both
exponents by 128 while reducing the external scale by 128 preserves
the result. This explains how the rescaled computation can retain the
low significant bits of the cancellation without widening the adder.

Retaining the product costs 48 coefficient bits. When its sign opposes
the addend, cancellation can make the lowest of those bits significant.
A Han–Carlson network allows the adder to obtain a high carry before
some low sum bits arrive. The normalization and rounding sections below
follow those bits through to the output word.

For the numerical consequences of fusing, Boldo and Muller ask how to
recover the error left by the *single* final rounding of an FMA. Their
problem starts where a correctly rounded unscaled operation ends.
[Exact and Approximated Error of the FMA](https://doi.org/10.1109/TC.2010.139)
([open paper](https://perso.ens-lyon.fr/jean-michel.muller/error_fma_TC_publie.pdf)).
-/

set_option autoImplicit false

namespace FormalArithmetic.Datapath

open FormalArithmetic.Float FormalArithmetic.Add

/-- **Source:** Russinoff Chapter 22, §§22.1–22.5.
**Definition:** Full-width significand multiplier for the graphics single-precision path.
**Rationale:** Widen both significands before multiplying.
**Formalization:** Width 48 accommodates their full product. -/
def product24 (a b : BitVec 24) : BitVec 48 :=
  a.setWidth 48 * b.setWidth 48

/-- **Source:** Russinoff Chapter 22, §§22.1–22.5.
**Statement:** Multiplication at the widened width keeps the whole unsigned product.
**Proof:** Use the bound for multiplying two 24-bit magnitudes.
**Formalization:** The width bound removes the output modulus. -/
theorem product24_correct (a b : BitVec 24) :
    (product24 a b).toNat = a.toNat * b.toNat := by
  rw [product24, BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth_of_le (by decide)]
  have ha : a.toNat < 2 ^ 24 := a.isLt
  have hb : b.toNat < 2 ^ 24 := b.isLt
  have h : a.toNat * b.toNat < 2 ^ 48 := by
    rw [show (48 : Nat) = 24 + 24 by decide, Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (Nat.two_pow_pos 24)
  exact Nat.mod_eq_of_lt h

/-- **Source:** Russinoff Chapter 22, §§22.1–22.5.
**Definition:** Increase a coefficient's low-bit weight by the common shift.
**Rationale:** A power-of-two rescale changes the exponent only.
**Formalization:** The coefficient is carried through directly. -/
def rescale (x : Dyadic) (shift : Int) : Dyadic := ⟨x.coefficient, x.exponent + shift⟩

/-- **Source:** Russinoff Chapter 22, §§22.1–22.5.
**Statement:** The encoded exponent shift multiplies the dyadic value by the same power of two.
**Proof:** Split the sum of exponents into a product of scales.
**Formalization:** The theorem also covers negative shifts. -/
theorem rescale_value (x : Dyadic) (shift : Int) :
    (rescale x shift).value = x.value * binaryScale shift := by
  simp only [rescale, Dyadic.value, binaryScale_add, Rat.mul_assoc]

/-- **Source:** Russinoff Chapter 22, §§22.1–22.5.
**Definition:** The pre-rounding graphics sum on the rescaled grid of §22.3.
**Rationale:** Lift both inputs and compensate in the external scale.
**Formalization:** A common Boolean selects the rescaling path. -/
def graphicsScaledSum (p c : Dyadic) (externalShift : Int) (lift : Bool) : Rat :=
  let offset : Int := if lift then 128 else 0
  (rescale (alignAdd (rescale p offset) (rescale c offset)) (externalShift - offset)).value

/-- **Source:** Russinoff Chapter 22, §§22.1–22.5.
**Statement:** The common rescaling commutes with exact addition and the compensating exponent
change. This covers both paths through the rescaling mux.
**Proof:** Factor out the common scale and cancel its exponent.
**Formalization:** This identity applies before any packing or rounding. -/
theorem graphicsScaledSum_correct (p c : Dyadic) (externalShift : Int) (lift : Bool) :
    graphicsScaledSum p c externalShift lift = (p.value + c.value) * binaryScale externalShift := by
  unfold graphicsScaledSum
  rw [rescale_value, alignAdd_correct, rescale_value, rescale_value, ← Rat.add_mul,
    Rat.mul_assoc, ← binaryScale_add]
  congr 2
  omega

/-- **Source:** Russinoff Chapter 22, §§22.1–22.5.
**Definition:** The prefix sum and carry used by a 64-bit Han–Carlson graphics adder.
The topology has three initial reduction levels.
**Rationale:** Share the Chapter 8 Han–Carlson network.
**Formalization:** The modeled prefix adder takes two words and a carry-in. -/
def graphicsAdd (x y : BitVec 64) (cin : Bool) : BitVec 64 × Bool :=
  addHanCarlson 3 6 x y cin

/-- **Source:** Russinoff Chapter 22, §§22.1–22.5.
**Statement:** The 64-bit prefix implementation retains the sum and outgoing carry.
**Proof:** Specialize the verified Han–Carlson sum theorem.
**Formalization:** The exact sum includes the carry with weight 2^64. -/
theorem graphicsAdd_correct (x y : BitVec 64) (cin : Bool) :
    x.toNat + y.toNat + cin.toNat =
      (graphicsAdd x y cin).1.toNat + 2 ^ 64 * (graphicsAdd x y cin).2.toNat := by
  exact addHanCarlson_correct 3 6 (by decide) x y cin

/-!
## Padding and anticipation

The graphics adder in §22.4 pads its 52 input carry pairs to 64.
Each low padding pair propagates any incoming carry and generates none.
For operand words this is equivalent to padding one operand with twelve
zeros and the other with twelve ones. The low bits absorb no carry
information needed by the high sum. The leading-zero anticipation
path uses the Chapter 8 predictor for either possible operand order.
-/

/-- **Source:** Russinoff §22.4 and HC52/HC64 in the companion RAC.
**Definition:** Use twelve neutral carry pairs at the low end of the 64-bit network.
**Rationale:** Pad the operands with complementary low bits to reproduce generate zero and propagate one.
**Formalization:** Retain the upper 52 sum bits and the carry-out. -/
def graphicsAdd52 (x y : BitVec 52) (cin : Bool) : BitVec 52 × Bool :=
  let total := graphicsAdd (x ++ 0#12) (y ++ 4095#12) cin
  (total.1.extractLsb' 12 52, total.2)

/-- **Source:** Russinoff §22.4, Lemma 22.13.
**Statement:** The twelve propagation columns preserve the result of 52-bit addition.
**Proof:** Divide the widened sum equation by the padding weight. The low column sum
is 4095 for zero carry and reaches 4096 for carry one.
**Formalization:** The proof recovers the high sum bits by an unsigned slice. -/
theorem graphicsAdd52_correct (x y : BitVec 52) (cin : Bool) :
    x.toNat + y.toNat + cin.toNat =
      (graphicsAdd52 x y cin).1.toNat + 2^52 * (graphicsAdd52 x y cin).2.toNat := by
  let total := graphicsAdd (x ++ 0#12) (y ++ 4095#12) cin
  have h := graphicsAdd_correct (x ++ 0#12) (y ++ 4095#12) cin
  change (x ++ 0#12).toNat + (y ++ 4095#12).toNat + cin.toNat =
    total.1.toNat + 2^64 * total.2.toNat at h
  have limit := total.1.isLt
  have top : total.1.toNat / 4096 < 2^52 := by
    simp only [Nat.reducePow] at limit ⊢
    omega
  change x.toNat + y.toNat + cin.toNat =
    (total.1.extractLsb' 12 52).toNat + 2^52 * total.2.toNat
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt top]
  simp only [BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod, Nat.add_zero] at h ⊢
  cases cin <;> simp only [Bool.toNat_false, Bool.toNat_true] at h ⊢ <;> omega

/-- **Source:** Russinoff §22.4, Lemma 22.18 and §8.3.
**Definition:** The 51-bit unknown-order pattern for two 52-bit operands.
**Rationale:** A shared predictor can compute before the ordered magnitude is resolved.
**Formalization:** The exponent-dependent normalization clamp is a separate operation. -/
def graphicsPredict (x y : BitVec 52) : BitVec 51 := unorderedSumPredictor x y

/-- **Source:** Russinoff §22.4, cancellation case from Lemma 8.28.
**Statement:** Complementary operands give an all-zero prediction.
**Proof:** Apply the Chapter 8 cancellation case for width 52.
**Formalization:** This condition holds before any exponent-dependent marker is inserted. -/
theorem graphicsPredict_cancellation (x y : BitVec 52)
    (h : x.toNat + y.toNat = 2^52 - 1) : (graphicsPredict x y).toNat = 0 :=
  (unorderedSumPredictor_cancellation x y).1 h

/-!
## Final rounding

A scale operation shifts the exact sum before rounding. The zero sign
uses the signs of the addend and product. If they differ, cancellation
returns negative zero only for rounding toward negative infinity. The
normal and subnormal paths use different grid spacing. A finite overflow
returns infinity in outward modes and the largest finite value in
saturating modes.
-/

/-- **Source:** Russinoff Chapter 22, §§22.1–22.5.
**Definition:** Decode the six rounding modes of Table 22.1.
**Rationale:** Retain the two extra rounding modes supported by the graphics instruction.
**Formalization:** Fin 6 excludes the reserved encodings. -/
def graphicsRoundingMode (mode : Fin 6) : RoundingMode :=
  match mode.val with
  | 0 => .towardPositive
  | 1 => .towardNegative
  | 2 => .towardZero
  | 3 => .nearestEven
  | 4 => .nearestAway
  | _ => .toOdd

/-- **Source:** Russinoff Chapter 22, §§22.1–22.5.
**Definition:** Interpret a 24-bit significand on the grid of its low bit.
The sign is separate so that the multiplier can preserve signed zero.
**Rationale:** Keep the sign through the coefficient decode.
**Formalization:** Its low-bit grid allows normal and subnormal inputs. -/
def graphicsOperand (coefficient : BitVec 24) (negative : Bool) (exponent : Int) : Dyadic :=
  ⟨if negative then -(coefficient.toNat : Int) else coefficient.toNat, exponent⟩

/-- **Source:** Russinoff Chapter 22, §§22.1–22.5.
**Definition:** Form the exact graphics product at the combined exponent.
**Rationale:** Multiply the widened unsigned coefficients and apply the product sign.
**Formalization:** The caller supplies the combined exponent. -/
def graphicsProduct (a b : BitVec 24) (negative : Bool) (exponent : Int) : Dyadic :=
  let coefficient := (product24 a b).toNat
  ⟨if negative then -(coefficient : Int) else coefficient, exponent⟩

/-- **Source:** Russinoff Chapter 22, §§22.1–22.5.
**Statement:** The graphics multiplier and exponent handoff represent the exact input product.
**Proof:** Use exact 48-bit multiplication and add the binary weights.
**Formalization:** Case-split on the operand signs. -/
theorem graphicsProduct_correct (a b : BitVec 24) (sa sb : Bool) (ea eb : Int) :
    (graphicsProduct a b (sa ^^ sb) (ea + eb)).value =
      (graphicsOperand a sa ea).value * (graphicsOperand b sb eb).value := by
  simp only [graphicsProduct, graphicsOperand, Dyadic.value, product24_correct, binaryScale_add]
  cases sa <;> cases sb <;>
    simp [Rat.intCast_neg, Rat.intCast_natCast, Rat.neg_mul, Rat.mul_neg,
      Rat.mul_assoc]
  all_goals
    rw [← Rat.mul_assoc _ _ (binaryScale eb),
      Rat.mul_comm (b.toNat : Rat) (binaryScale ea), Rat.mul_assoc]

/-- **Source:** Russinoff Chapter 22, §§22.1–22.5.
**Definition:** Round a finite graphics result to its single-precision destination.
**Rationale:** Distinguish exact zero, the subnormal grid, and normal rounding.
**Formalization:** Return the single-precision encoding through the exact encoder. -/
def graphicsRound (mode : RoundingMode) (negativeZero : Bool) (u : Rat) : Option (BitVec 32) :=
  let f := singleFormat
  let negative := decide (u < 0)
  let encode := fun signedZero v => (encodeFinite f signedZero v).map packFields
  if u = 0 then some (packFields (zeroFields f negativeZero))
  else if u.abs < binaryScale (ISA.Arm.minNormalExponent f) then
    encode negative (roundDenormal mode f.precision (ISA.Arm.minNormalExponent f) u).value
  else
    let rounded := (roundPrecision mode f.precision u).value
    if ISA.Arm.maxNormal f < rounded.abs then
      if mode == .towardZero ||
        (mode == .towardNegative && !negative) || (mode == .towardPositive && negative)
      then encode negative (if negative then -ISA.Arm.maxNormal f else ISA.Arm.maxNormal f)
      else some (packFields (infinityFields f negative))
    else encode negative rounded

/-- **Source:** Russinoff Chapter 22, §§22.1–22.5.
**Definition:** Finite graphics FMA with a rescaling mux and one final rounding.
**Rationale:** Feed the rescaled exact sum to the output rounding path.
**Formalization:** The inputs give unpacked significands and exponents. -/
def graphicsFMA (mode : Fin 6) (a b c : BitVec 24) (sa sb sc : Bool)
    (ea eb ec scale : Int) (lift : Bool) : Option (BitVec 32) :=
  let r := graphicsRoundingMode mode
  let sp := sa ^^ sb
  let sz := if sp == sc then sc else r == .towardNegative
  graphicsRound r sz (graphicsScaledSum
    (graphicsProduct a b sp (ea + eb)) (graphicsOperand c sc ec) scale lift)

/-- **Source:** Russinoff Chapter 22, §§22.1–22.5.
**Statement:** The product, alignment, and compensating shift give the exact input to
one rounding, whichever path the rescaling mux selects.
**Proof:** Rewrite using exact multiplication and the rescaling theorem.
**Formalization:** The rounding path receives precisely the mathematical scaled sum. -/
theorem graphicsFMA_correct (mode : Fin 6) (a b c : BitVec 24) (sa sb sc : Bool)
    (ea eb ec scale : Int) (lift : Bool) :
    graphicsFMA mode a b c sa sb sc ea eb ec scale lift =
      graphicsRound (graphicsRoundingMode mode)
        (if (sa ^^ sb) == sc then sc else graphicsRoundingMode mode == .towardNegative)
        (((graphicsOperand a sa ea).value * (graphicsOperand b sb eb).value +
          (graphicsOperand c sc ec).value) * binaryScale scale) := by
  rw [graphicsFMA, graphicsScaledSum_correct, graphicsProduct_correct]

end FormalArithmetic.Datapath
