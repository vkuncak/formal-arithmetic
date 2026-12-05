import FormalArithmetic.Mul.CorrectedMultiplier
import FormalArithmetic.ISA.Arm

/-!
# A double-precision significand product

Two binary64 encodings of 1 have zero fraction fields. A multiplier that
used just the stored fractions would compute zero for $1\times1$. Each
normal operand has an implicit leading one, while subnormal operands have
a zero in that position. Section 16.2 accounts for both cases inside the
compressor tree, allowing the same Booth recoder to handle the stored bits.

Write the integer coefficients as $a+A2^{52}$ and $b+B2^{52}$, where $a,b$
are the stored fractions and $A,B$ are the leading-bit flags. Distributing
the product gives $ab$, $Ab2^{52}$, $Ba2^{52}$ and $AB2^{104}$. In the
example of two ones, only the last term survives. Its coefficient $2^{104}$
has the combined weight $2^{-104}$ and represents exactly 1.

The Chapter 9 Booth network supplies the stored-fraction product. The
model first proves the four-term identity with separate correction inputs,
then checks the circuit that adds the implicit-bit rows in a shared tree.
Keeping the full 106-bit product gives a fused adder access to low bits
that a standalone binary64 multiplication could round away.
-/

set_option autoImplicit false

namespace FormalArithmetic.Datapath

open FormalArithmetic.Mul FormalArithmetic.Float

/-- **Source:** Russinoff §§16.1–16.5, in particular Lemma 16.1 and Corollary 16.2.
**Definition:** Restore the leading bit of a binary64 significand.
**Rationale:** The hidden-bit flag chooses a contribution just above the stored fraction.
**Formalization:** The definition is generic in the width of the fraction. -/
def restoreSignificand {w : Nat} (fraction : BitVec w) (normal : Bool) : Nat :=
  fraction.toNat + (if normal then 2 ^ w else 0)

/-- **Source:** Russinoff §§16.1–16.5, in particular Lemma 16.1 and Corollary 16.2.
**Definition:** Combine a verified radix-4 Booth product with the two leading-bit
cross terms. The final term is present exactly when both inputs are normal.
**Rationale:** Expand the product into the Booth term and the leading-bit corrections.
**Formalization:** The compressor output has the sum of the two restored widths. -/
def significandProduct {w : Nat} (a b : BitVec w) (aNormal bNormal : Bool) : BitVec ((w + 1) + (w + 1)) :=
  compressArray ((w + 1) + (w + 1))
    [(multiplyUnsigned4 a b).toNat,
      if aNormal then b.toNat * 2 ^ w else 0,
      if bNormal then a.toNat * 2 ^ w else 0,
      if aNormal && bNormal then 2 ^ (w + w) else 0]

private theorem restoreSignificand_lt {w : Nat} (a : BitVec w) (normal : Bool) :
    restoreSignificand a normal < 2 ^ (w + 1) := by
  have h := a.isLt
  rw [Nat.pow_succ]
  cases normal <;> simp only [restoreSignificand, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- **Source:** Russinoff §§16.1–16.5, in particular Lemma 16.1 and Corollary 16.2.
**Statement:** Lemma 16.1 for the stored-fraction Booth network and leading-bit corrections.
The result is exact even when the high product bit is set.
**Proof:** Distribute the algebraic product and use the compressor sum theorem.
**Formalization:** A width bound removes the output modulus. -/
theorem significandProduct_correct {w : Nat} (a b : BitVec w) (an bn : Bool) :
    (significandProduct a b an bn).toNat = restoreSignificand a an * restoreSignificand b bn := by
  have h : restoreSignificand a an * restoreSignificand b bn < 2 ^ ((w + 1) + (w + 1)) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (restoreSignificand_lt a an)
      (Nat.le_of_lt (restoreSignificand_lt b bn)) (Nat.two_pow_pos _)
  rw [significandProduct, compressArray_correct, BitVec.toNat_ofNat, multiplyUnsigned4_correct]
  have sum : [a.toNat * b.toNat,
      if an then b.toNat * 2 ^ w else 0,
      if bn then a.toNat * 2 ^ w else 0,
      if an && bn then 2 ^ (w + w) else 0].sum =
      restoreSignificand a an * restoreSignificand b bn := by
    cases an <;> cases bn <;>
      simp [restoreSignificand, Nat.mul_add, Nat.add_mul, Nat.pow_add] <;>
      ac_rfl
  rw [sum, Nat.mod_eq_of_lt h]

/-- **Source:** Russinoff §§16.1–16.5, in particular Lemma 16.1 and Corollary 16.2.
**Definition:** Restore the leading bit of the Chapter 16 binary64 significand.
**Rationale:** A binary64 normal stores 52 low fraction bits.
**Formalization:** This is the 52-bit instance of leading-bit restoration. -/
def significand53 (fraction : BitVec 52) (normal : Bool) : Nat :=
  restoreSignificand fraction normal

/-- **Source:** Russinoff §§16.1–16.5, in particular Lemma 16.1 and Corollary 16.2.
**Definition:** The 106-bit coefficient for two binary64 significands.
**Rationale:** Compose the Chapter 9 network with the two leading-bit controls.
**Formalization:** The output carries 106 coefficient bits. -/
def product53 (a b : BitVec 52) (an bn : Bool) : BitVec 106 :=
  significandProduct a b an bn

/-- **Source:** Russinoff §§16.1–16.5, in particular Lemma 16.1 and Corollary 16.2.
**Statement:** The double-precision instance of Lemma 16.1.
**Proof:** Specialize the generic leading-bit product identity.
**Formalization:** The equality is on unsigned decoded magnitudes. -/
theorem product53_correct (a b : BitVec 52) (an bn : Bool) :
    (product53 a b an bn).toNat = significand53 a an * significand53 b bn :=
  significandProduct_correct a b an bn

/-- **Source:** Russinoff §§16.1–16.5, in particular Lemma 16.1 and Corollary 16.2.
**Definition:** The exact handoff from a multiplier to a fused adder. The exponent gives
the weight of the low coefficient bit and the sign remains separate.
**Rationale:** Keep coefficient, low-bit weight, and sign until the fused add.
**Formalization:** The coefficient fits in a 106-bit word. -/
structure Product64 where
  negative : Bool
  exponent : Int
  coefficient : BitVec 106

/-- **Source:** Russinoff §§16.1–16.5, in particular Lemma 16.1 and Corollary 16.2.
**Definition:** Decode the unrounded product.
**Rationale:** Interpret the coefficient on its binary grid.
**Formalization:** The rational specification gives the sign and magnitude separately. -/
def Product64.value (p : Product64) : Rat :=
  (if p.negative then -1 else 1) * (p.coefficient.toNat : Rat) * binaryScale p.exponent

/-- **Source:** Russinoff §§16.1–16.5, in particular Lemma 16.1 and Corollary 16.2.
**Definition:** Compose the unsigned product network with sign XOR and exponent addition.
**Rationale:** The exact product combines sign XOR and a sum of exponents.
**Formalization:** Its coefficient is the output of the 53-bit multiplier. -/
def unrounded64 (a b : BitVec 52) (an bn signA signB : Bool)
    (expA expB : Int) : Product64 :=
  ⟨signA ^^ signB, expA + expB, product53 a b an bn⟩

/-- **Source:** Russinoff §§16.1–16.5, in particular Lemma 16.1 and Corollary 16.2.
**Statement:** The handoff satisfies Corollary 16.2 with exponents expressed as low-bit weights.
**Proof:** Use exact coefficient multiplication and add the binary exponents.
**Formalization:** The low-bit weights absorb the constant offset in Corollary 16.2. -/
theorem unrounded64_correct (a b : BitVec 52) (an bn sa sb : Bool) (ea eb : Int) :
    (unrounded64 a b an bn sa sb ea eb).value =
      ((if sa then -1 else 1) * (significand53 a an : Rat) * binaryScale ea) *
      ((if sb then -1 else 1) * (significand53 b bn : Rat) * binaryScale eb) := by
  simp only [unrounded64, Product64.value, product53_correct, Rat.natCast_mul, binaryScale_add]
  cases sa <;> cases sb <;>
    simp [Rat.neg_mul, Rat.mul_neg, Rat.mul_assoc]
  all_goals
    rw [← Rat.mul_assoc _ _ (binaryScale eb),
      Rat.mul_comm (↑(significand53 b bn) : Rat) (binaryScale ea), Rat.mul_assoc]

/-- **Source:** Russinoff §§16.1–16.5, in particular Lemma 16.1 and Corollary 16.2.
**Definition:** Pass the exact multiplier output to the independent Arm rounding and
status specification for standalone finite FMUL.
**Rationale:** The nonfused path rounds the decoded coefficient exactly once.
**Formalization:** Status is produced by the architecture reference. -/
def roundProduct64 (status : BitVec 32) (product : Product64) :
    Option (ISA.Arm.Result doubleFormat) :=
  ISA.Arm.finish .double status product.negative product.value

/-- **Source:** Russinoff §16.1, numerical operands.
**Definition:** Binary64 fields as a sign, low-bit weight, stored fraction, and leading bit.
**Rationale:** A normal word restores the hidden bit. A subnormal word uses the fixed exponent.
**Formalization:** Zero uses a zero coefficient with the original sign. -/
structure Finite64 where
  sign : Bool
  exponent : Int
  fraction : BitVec 52
  leading : Bool

/-- **Source:** Russinoff §16.1 and Corollary 16.2.
**Definition:** Interpret a binary64 operand on its coefficient grid.
**Rationale:** Keep the full significance of the stored low bits before arithmetic.
**Formalization:** Use the same interpretation as the unrounded product. -/
def Finite64.value (x : Finite64) : Rat :=
  (if x.sign then -1 else 1) * (significand53 x.fraction x.leading : Rat) * binaryScale x.exponent

/-- **Source:** Russinoff §16.1.
**Definition:** Unpack the finite inputs to the significand multiplier.
**Rationale:** Identify the low-bit weight from whether the exponent field is zero.
**Formalization:** The exact numeric stage accepts zero, subnormal and normal values. -/
def finite64 (fields : Fields doubleFormat) : Option Finite64 :=
  match classify fields with
  | .zero => some ⟨fields.negative, 0, 0, false⟩
  | .denormal => some ⟨fields.negative, -1074, fields.significand, false⟩
  | .normal => some ⟨fields.negative, (fields.exponent.toNat : Int) - 1075, fields.significand, true⟩
  | _ => none

/-- **Source:** Russinoff §16.1.
**Statement:** A successfully unpacked operand agrees with the Chapter 5 decoder.
**Proof:** Expand the decoding at each of the three accepted classes.
**Formalization:** Equality includes the sign of an encoded zero. -/
theorem finite64_sound (fields : Fields doubleFormat) (x : Finite64) (h : finite64 fields = some x) :
    decodeFinite fields = some (x.sign, x.value) := by
  unfold finite64 at h
  cases hc : classify fields <;> simp only [hc] at h
  all_goals try contradiction
  all_goals
    cases h
    rw [decodeFinite, hc]
  · simp [Finite64.value, significand53, restoreSignificand, Rat.mul_zero, Rat.zero_mul]
  · change some (fields.negative, if fields.negative then -(_ : Rat) else _) = _
    cases fields.negative <;>
      simp [Finite64.value, significand53, restoreSignificand, Rat.neg_mul] <;> rfl
  · let frac := fields.significand.toNat
    let exp : Int := fields.exponent.toNat
    change some (fields.negative,
      if fields.negative then -(((2 ^ 52 + frac : Nat) : Rat) * binaryScale (exp - 1023 + 1 - 53))
      else ((2 ^ 52 + frac : Nat) : Rat) * binaryScale (exp - 1023 + 1 - 53)) = _
    rw [show exp - 1023 + 1 - 53 = exp - 1075 by omega, Nat.add_comm (2 ^ 52) frac]
    cases fields.negative <;>
      simp [Finite64.value, significand53, restoreSignificand, Rat.neg_mul, frac, exp] <;> rfl

/-- **Source:** Russinoff §§16.2–16.5.
**Definition:** Run the finite multiply datapath on unpacked binary64 operands.
**Rationale:** The rounded FMUL path consumes the same exact product as the fused path.
**Formalization:** Round once and apply the Arm status policy. -/
def finiteMultiply64 (r : BitVec 32) (a b : Finite64) : Option (ISA.Arm.Result doubleFormat) :=
  roundProduct64 r (unrounded64 a.fraction b.fraction a.leading b.leading
    a.sign b.sign a.exponent b.exponent)

/-- **Source:** Russinoff Theorem 16.1, finite arithmetic path.
**Statement:** The finite multiplier returns the architectural rounding of
the exact product and its corresponding updated flags.
**Proof:** Apply the unrounded product theorem before rounding.
**Formalization:** The input records carry the effective operands after exception handling. -/
theorem finiteMultiply64_correct (r : BitVec 32) (a b : Finite64) :
    finiteMultiply64 r a b = ISA.Arm.finish .double r (a.sign ^^ b.sign) (a.value * b.value) := by
  simp only [finiteMultiply64, roundProduct64, unrounded64_correct]
  rfl

/-- **Source:** Russinoff §§16.1–16.5.
**Definition:** Dispatch encoded operands through the finite Booth datapath or
the Chapter 14 exceptional and input-flush path.
**Rationale:** The same unrounded product is available for the fused datapath.
**Formalization:** The result includes both encoded data and FPSCR. -/
def multiply64 (r : BitVec 32) (a b : BitVec doubleFormat.width) : Option (ISA.Arm.Result doubleFormat) :=
  if r.getLsbD 24 then ISA.Arm.binary .double .mul r a b
  else match finite64 (unpackFields a), finite64 (unpackFields b) with
    | some a', some b' => finiteMultiply64 r a' b'
    | _, _ => ISA.Arm.binary .double .mul r a b

/-- **Source:** Russinoff Theorem 16.1, encoded-result and status contract.
**Statement:** The finite Booth datapath with the shared architectural path
refines the Chapter 14 multiplication reference on all binary64 words.
**Proof:** The finite operand decoder and exact product determine the
input to common rounding. Other inputs take the architectural path.
**Formalization:** This is an equivalence for the Lean wrapper with
shared exception and rounding logic. -/
theorem multiply64_correct (r : BitVec 32) (a b : BitVec doubleFormat.width) :
    multiply64 r a b = ISA.Arm.binary .double .mul r a b := by
  by_cases hf : r.getLsbD 24 = true
  · simp only [multiply64, ite_eq_left hf]
  · rw [multiply64, ite_eq_right hf]
    have off : r.getLsbD 24 = false := by cases h : r.getLsbD 24 <;> simp_all
    cases ha : finite64 (unpackFields (f := doubleFormat) a) with
    | none => rfl
    | some x =>
      cases hb : finite64 (unpackFields (f := doubleFormat) b) with
      | none => rfl
      | some y =>
        change finiteMultiply64 r x y = _
        rw [finiteMultiply64_correct]
        symm
        exact ISA.Arm.binary_mul_finite .double r a b x.sign y.sign x.value y.value off
          (finite64_sound _ _ ha) (finite64_sound _ _ hb)

end FormalArithmetic.Datapath
