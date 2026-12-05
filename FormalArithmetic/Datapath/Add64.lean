import FormalArithmetic.Datapath.Multiply64
import FormalArithmetic.Float.WordRounding

/-!
# Alignment, cancellation and fused addition

Two additions stress opposite ends of a significand. In $1-7/8$,
cancellation makes a low bit the leading bit of the answer. In
$1-2^{-110}$, the tiny operand is too far away for both leading ones to fit
in the binary64 adder, yet it puts the answer strictly below one. The unit
must preserve enough information to round both results, including knowing
when a result rounded to one was inexact.

Writing both significands as integers on a common grid gives an exact
reference for either case (§17.2). The bounded circuit keeps the leading
bits and summarizes the discarded tail. The guard bit marks half a rounding
unit and sticky records whether any lower bit was one. Chapter 6 explains
how these two bits determine the rounding decision.

For example, the coefficients of $1$ and $-7/8$ are $1$ at weight $2^0$
and $-7$ at weight $2^{-3}$. The aligning shift puts the first coefficient
at $8$ on the second grid. Adding the coefficients gives $1$, whose weight
is still $2^{-3}$. The sign and exponent of the result must reflect that
cancellation. In a fused operation one of the inputs to alignment comes
from the unrounded Chapter 16 product.

As an encoded check, binary64 words `0x3ff0000000000000` and
`0x4000000000000000` represent 1 and 2. With default FPSCR, adding
them returns `0x4008000000000000` (3) and the fused expression
$1+2\cdot2$ returns `0x4014000000000000` (5). In the source timing
described at the start of Chapter 17, leading-zero anticipation
overlaps the alignment and addition in the first cycle. The
second cycle handles exponent calculation and rounding. The
finite result theorems here describe the arithmetic composition.

For a second adder design, Seidel and Even explain how the exponent gap
can separate the work of cancellation from wide alignment. Their near and
far paths give a useful comparison for the two cases above.
[On the Design of Fast IEEE Floating-Point Adders](https://doi.org/10.1109/ARITH.2001.930118)
([open paper](https://web.stanford.edu/class/ee486/doc/seidel2001.pdf)).

-/

set_option autoImplicit false

namespace FormalArithmetic.Datapath

open FormalArithmetic.Float

/-- **Source:** Russinoff §§17.2–17.3 and §17.7.
**Definition:** A signed coefficient and the exponent of its low bit.
**Rationale:** A binary coefficient is positioned by its low-bit weight.
**Formalization:** A signed integer carries cancellation exactly. -/
structure Dyadic where
  coefficient : Int
  exponent : Int

/-- **Source:** Russinoff §§17.2–17.3 and §17.7.
**Definition:** Mathematical value of the stored coefficient on its binary grid.
**Rationale:** Interpret the signed integer on its binary grid.
**Formalization:** The rational value is used in refinement statements. -/
def Dyadic.value (x : Dyadic) : Rat := (x.coefficient : Rat) * binaryScale x.exponent

private theorem scaleNat (n : Nat) : binaryScale (n : Int) = ((2 ^ n : Int) : Rat) := by
  rw [Rat.intCast_pow]
  simp [binaryScale, Rat.zpow_natCast]

/-- **Source:** Russinoff §§17.2–17.3 and §17.7.
**Definition:** Align to a common finer grid by shifting each signed coefficient left
by its exponent difference, then add. The result retains all the bits
needed for a single final rounding.
**Rationale:** Shifts move both inputs to the grid of the smaller exponent.
**Formalization:** Integer coefficients retain all bits of the alignment. -/
def alignAdd (a b : Dyadic) : Dyadic :=
  let target := min a.exponent b.exponent
  ⟨a.coefficient * 2 ^ (a.exponent - target).toNat +
   b.coefficient * 2 ^ (b.exponent - target).toNat, target⟩

private theorem shiftedValue (x : Dyadic) (target : Int) (h : target ≤ x.exponent) :
    ((x.coefficient * 2 ^ (x.exponent - target).toNat : Int) : Rat) * binaryScale target =
      x.value := by
  have he : (↑(x.exponent - target).toNat : Int) + target = x.exponent := by omega
  rw [Rat.intCast_mul, ← scaleNat, Rat.mul_assoc, ← binaryScale_add, he, Dyadic.value]

/-- **Source:** Russinoff §§17.2–17.3 and §17.7.
**Statement:** Exact alignment respects addition, including complete cancellation.
**Proof:** Use the power-of-two multiplication identity for each aligning shift.
**Formalization:** Apply the distributive law on the common grid. -/
theorem alignAdd_correct (a b : Dyadic) : (alignAdd a b).value = a.value + b.value := by
  simp only [alignAdd, Dyadic.value, Rat.intCast_add, Rat.add_mul]
  rw [shiftedValue a _ (Int.min_le_left ..), shiftedValue b _ (Int.min_le_right ..)]
  rfl

/-- **Source:** Russinoff §§17.2–17.3 and §17.7.
**Definition:** Project the discarded magnitude to a guard bit and a sticky bit for a
right alignment of the given distance.
**Rationale:** A right shift discards an integer remainder.
**Formalization:** The Chapter 6 guard and sticky operation classifies that remainder. -/
def alignmentTail (magnitude distance : Nat) : Bool × Bool :=
  fixedGuardSticky magnitude distance

/-- **Source:** Russinoff §§17.2–17.3 and §17.7.
**Statement:** The guard and sticky describe precisely the discarded fractional units.
**Proof:** Reuse the Chapter 6 bit-to-remainder theorem.
**Formalization:** The contract applies even if the distance exceeds the live bits. -/
theorem alignmentTail_correct (magnitude distance : Nat) :
    alignmentTail magnitude distance =
      guardSticky ((magnitude % 2 ^ distance : Nat) / ((2 ^ distance : Nat) : Rat)) :=
  fixedGuardSticky_exact magnitude distance

/-- **Source:** Russinoff §§17.2–17.3 and §17.7.
**Definition:** Reinterpret the full multiplier output as a signed coefficient for the adder.
**Rationale:** Transfer the sign into the coefficient before adding.
**Formalization:** The 106-bit magnitude widens to an integer. -/
def productOperand (p : Product64) : Dyadic :=
  ⟨if p.negative then -(p.coefficient.toNat : Int) else p.coefficient.toNat, p.exponent⟩

/-- **Source:** Russinoff §§17.2–17.3 and §17.7.
**Statement:** The reinterpretation retains the product's exact value.
**Proof:** Split on the sign and simplify the decoded rational.
**Formalization:** The exponent is unchanged in this reinterpretation. -/
theorem productOperand_correct (p : Product64) : (productOperand p).value = p.value := by
  cases p with
  | mk sign exp coefficient =>
    cases sign <;> simp [productOperand, Dyadic.value, Product64.value, Rat.intCast_neg, Rat.intCast_natCast, Rat.neg_mul]

/-- **Source:** Russinoff §§17.2–17.3 and §17.7.
**Definition:** Combine a finite unrounded product with a finite addend and round once.
**Rationale:** Align and add before calling the architecture rounding path.
**Formalization:** The input sign for exact zero comes from the caller. -/
def fusedAdd64 (r : BitVec 32) (negativeZero : Bool) (p : Product64) (c : Dyadic) :
    Option (ISA.Arm.Result doubleFormat) :=
  ISA.Arm.finish .double r negativeZero (alignAdd (productOperand p) c).value

/-- **Source:** Russinoff §§17.2–17.3 and §17.7.
**Statement:** The finite fused adder refines one rounding of the exact product plus addend.
The caller supplies the signed-zero rule and handles exceptions before
entering the finite datapath.
**Proof:** Rewrite the two alignment operands to their exact rational interpretations.
**Formalization:** The theorem is for the finite datapath after input handling. -/
theorem fusedAdd64_correct (r : BitVec 32) (z : Bool) (p : Product64) (c : Dyadic) :
    fusedAdd64 r z p c = ISA.Arm.finish .double r z (p.value + c.value) := by
  rw [fusedAdd64, alignAdd_correct, productOperand_correct]

/-- **Source:** Russinoff §§17.2–17.3 and §17.7.
**Statement:** Cancellation across a three-bit exponent difference leaves one unit of
the finer grid.
**Proof:** Evaluate the two aligned coefficients and decode the difference.
**Formalization:** Kernel computation checks the cancellation example. -/
theorem alignment_example : (alignAdd ⟨1, 0⟩ ⟨-7, -3⟩).value = 1 / 8 := by decide +kernel

/-- **Source:** Russinoff §17.1, finite addend reconstruction.
**Definition:** Read the exact signed coefficient and low-bit weight of a finite operand.
**Rationale:** Apply the operand sign before alignment.
**Formalization:** Subnormal inputs retain the fixed grid supplied by finite64. -/
def finiteOperand64 (x : Finite64) : Dyadic :=
  let k := (significand53 x.fraction x.leading : Int)
  ⟨if x.sign then -k else k, x.exponent⟩

/-- **Source:** Russinoff §17.1.
**Statement:** The adder input grid represents the decoded finite operand.
**Proof:** Split on the sign and evaluate the signed coefficient.
**Formalization:** The theorem preserves even the smallest nonzero coefficient. -/
theorem finiteOperand64_correct (x : Finite64) : (finiteOperand64 x).value = x.value := by
  cases x with
  | mk sign exponent fraction leading =>
    cases sign <;> simp [finiteOperand64, Dyadic.value, Finite64.value,
      Rat.intCast_neg, Rat.intCast_natCast, Rat.neg_mul]

/-- **Source:** Russinoff §§17.1–17.7.
**Definition:** Combine the decoded finite operands for a scalar fused operation.
**Rationale:** Carry the full product to the adder and apply rounding after cancellation.
**Formalization:** The addend is first, as in the architecture reference. -/
def finiteFused64 (r : BitVec 32) (a b c : Finite64) : Option (ISA.Arm.Result doubleFormat) :=
  let product := unrounded64 b.fraction c.fraction b.leading c.leading b.sign c.sign
    b.exponent c.exponent
  fusedAdd64 r (ISA.Arm.sumZeroSign r a.sign product.negative) product (finiteOperand64 a)

/-- **Source:** Russinoff Theorem 17.2, finite fused path.
**Statement:** The finite datapath has the result and status of one
architectural rounding of the exact fused sum.
**Proof:** Compose the multiplier, alignment, and final rounding contracts.
**Formalization:** This covers arbitrary finite coefficients and binary exponents. -/
theorem finiteFused64_correct (r : BitVec 32) (a b c : Finite64) :
    finiteFused64 r a b c =
      ISA.Arm.finish .double r (ISA.Arm.sumZeroSign r a.sign (b.sign ^^ c.sign))
        (a.value + b.value * c.value) := by
  rw [finiteFused64, fusedAdd64_correct, finiteOperand64_correct, Rat.add_comm, unrounded64_correct]
  rfl

/-- **Source:** Russinoff §17.7, encoded fused result.
**Definition:** Decode and dispatch the three inputs to exact fused addition.
**Rationale:** Share the architecture's pre-computation path for special and flushed inputs.
**Formalization:** The finite branch uses the verified Chapter 16 Booth product. -/
def fused64 (r : BitVec 32) (a b c : BitVec doubleFormat.width) : Option (ISA.Arm.Result doubleFormat) :=
  if r.getLsbD 24 then ISA.Arm.fused .double r a b c
  else match finite64 (unpackFields a), finite64 (unpackFields b), finite64 (unpackFields c) with
    | some a', some b', some c' => finiteFused64 r a' b' c'
    | _, _, _ => ISA.Arm.fused .double r a b c

/-- **Source:** Russinoff Theorem 17.2, encoded-result and status contract.
**Statement:** The fused wrapper agrees with the Chapter 14 reference on all binary64 inputs.
**Proof:** Apply exact finite decoding and the multiplier-to-adder refinement.
**Formalization:** The Lean wrapper shares exceptional paths and output rounding with the reference. -/
theorem fused64_correct (r : BitVec 32) (a b c : BitVec doubleFormat.width) :
    fused64 r a b c = ISA.Arm.fused .double r a b c := by
  by_cases hf : r.getLsbD 24 = true
  · simp only [fused64, ite_eq_left hf]
  · rw [fused64, ite_eq_right hf]
    have off : r.getLsbD 24 = false := by cases h : r.getLsbD 24 <;> simp_all
    cases ha : finite64 (unpackFields (f := doubleFormat) a) with
    | none => rfl
    | some x =>
      cases hb : finite64 (unpackFields (f := doubleFormat) b) with
      | none => rfl
      | some y =>
        cases hc : finite64 (unpackFields (f := doubleFormat) c) with
        | none => rfl
        | some z =>
          change finiteFused64 r x y z = _
          rw [finiteFused64_correct]
          symm
          exact ISA.Arm.fused_finite .double r a b c x.sign y.sign z.sign x.value y.value z.value off
            (finite64_sound _ _ ha) (finite64_sound _ _ hb) (finite64_sound _ _ hc)

/-- **Source:** Russinoff §§17.2–17.6, finite addition.
**Definition:** Align two finite operands and round their signed sum.
**Rationale:** Both coefficients have the same low-bit weight at the addition.
**Formalization:** The shared architecture rounder returns data and status. -/
def finiteAdd64 (r : BitVec 32) (x y : Finite64) : Option (ISA.Arm.Result doubleFormat) :=
  ISA.Arm.finish .double r (ISA.Arm.sumZeroSign r x.sign y.sign)
    (alignAdd (finiteOperand64 x) (finiteOperand64 y)).value

/-- **Source:** Russinoff §17.7, FADD dispatch.
**Definition:** Use the finite alignment datapath after classification.
**Rationale:** Special cases and input flush use the architecture path.
**Formalization:** Both paths take sampled FPSCR and return a data and status pair. -/
def add64 (r : BitVec 32) (a b : BitVec doubleFormat.width) :
    Option (ISA.Arm.Result doubleFormat) :=
  if r.getLsbD 24 then ISA.Arm.binary .double .add r a b
  else match finite64 (unpackFields a), finite64 (unpackFields b) with
    | some x, some y => finiteAdd64 r x y
    | _, _ => ISA.Arm.binary .double .add r a b

/-- **Source:** Russinoff Theorem 17.1, encoded-result and status contract.
**Statement:** The addition wrapper agrees with the Arm scalar reference.
**Proof:** Compose finite decoding with exact addition on the common grid.
**Formalization:** Nonfinite inputs and flushing use the shared architecture path. -/
theorem add64_correct (r : BitVec 32) (a b : BitVec doubleFormat.width) :
    add64 r a b = ISA.Arm.binary .double .add r a b := by
  by_cases hf : r.getLsbD 24 = true
  · simp only [add64, ite_eq_left hf]
  · rw [add64, ite_eq_right hf]
    have off : r.getLsbD 24 = false := by cases h : r.getLsbD 24 <;> simp_all
    cases ha : finite64 (unpackFields (f := doubleFormat) a) with
    | none => rfl
    | some x =>
      cases hb : finite64 (unpackFields (f := doubleFormat) b) with
      | none => rfl
      | some y =>
        change finiteAdd64 r x y = _
        rw [finiteAdd64, alignAdd_correct, finiteOperand64_correct, finiteOperand64_correct]
        symm
        exact ISA.Arm.binary_add_finite .double r a b x.sign y.sign x.value y.value off
          (finite64_sound _ _ ha) (finite64_sound _ _ hb)

end FormalArithmetic.Datapath
