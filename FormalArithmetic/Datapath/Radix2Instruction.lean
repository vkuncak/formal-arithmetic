import FormalArithmetic.Datapath.Radix2Words
import FormalArithmetic.Datapath.DivisionInstruction

set_option autoImplicit false

/-!
# Binary16, binary32, and binary64 division

Chapter 21 uses the unprescaled operand significands. The restored
integer significand is shifted until its leading one reaches bit 55.
The same shift is subtracted from its exponent. The two resulting 58-bit
words lie between $2^{55}$ and $2^{56}$, so their ratio lies between
one half and two. If the numerator word is smaller than the divisor word,
the leading quotient exponent is one below the exponent difference.

The final exponent chooses the normal or subnormal rounding grid. The
finite-word result supplies the guard bit and its residual corrects sticky.
The rounding and exception layer encodes the rounded value and merges
new flags into the incoming FPSCR.
-/

namespace FormalArithmetic.Datapath.Radix2

open FormalArithmetic.Float FormalArithmetic.ISA.Arm
open FormalArithmetic.Datapath.Radix8 (DivisionOperand)

private def alignedCoefficient (raw : BitVec 53) : Nat :=
  raw.toNat * 2^(55-raw.toNat.log2)

private theorem alignedCoefficient_bounds (raw : BitVec 53) (nz : raw.toNat ≠ 0) :
    2^55 ≤ alignedCoefficient raw ∧ alignedCoefficient raw < 2^56 := by
  have e : raw.toNat.log2 < 53 := (Nat.log2_lt nz).mpr raw.isLt
  have ⟨low, high⟩ := (Nat.log2_eq_iff nz).mp (Eq.refl _)
  have low' := Nat.mul_le_mul_right (2^(55-raw.toNat.log2)) low
  have high' := Nat.mul_lt_mul_of_pos_right high (Nat.two_pow_pos (55-raw.toNat.log2))
  rw [← Nat.pow_add, show raw.toNat.log2+(55-raw.toNat.log2)=55 by omega] at low'
  rw [← Nat.pow_add, show (raw.toNat.log2+1)+(55-raw.toNat.log2)=56 by omega] at high'
  exact ⟨low', high'⟩

/-- **Source:** Russinoff §21.2, Lemma 21.2.
**Definition:** The normalized 58-bit fixed-point significand of a decoded operand.
**Rationale:** Put the leading one at bit 55 for the common signed remainder scale.
**Formalization:** All source formats use the 53-bit coefficient returned by the decoder. -/
def operandWord (a : DivisionOperand) : BitVec 58 :=
  BitVec.ofNat 58 (alignedCoefficient a.raw)

private theorem operandWord_nat (a : DivisionOperand) (nz : a.raw.toNat ≠ 0) :
    (operandWord a).toNat = alignedCoefficient a.raw := by
  rw [operandWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (alignedCoefficient_bounds a.raw nz).2; omega)]

private theorem operandWord_int (a : DivisionOperand) (nz : a.raw.toNat ≠ 0) :
    (operandWord a).toInt = alignedCoefficient a.raw := by
  rw [BitVec.toInt_eq_toNat_bmod, operandWord_nat a nz, Int.bmod_eq_of_le]
  all_goals have h := (alignedCoefficient_bounds a.raw nz).2; omega

private theorem operandWord_bounds (a : DivisionOperand) (nz : a.raw.toNat ≠ 0) :
    (2^55 : Int) ≤ (operandWord a).toInt ∧ (operandWord a).toInt < 2^56 := by
  rw [operandWord_int a nz]
  have bounds := alignedCoefficient_bounds a.raw nz
  omega

private theorem operandWord_align (p : Precision) (a : DivisionOperand) (nz : a.raw.toNat ≠ 0)
    (bound : a.raw.toNat < 2^p.format.precision) : RowAligned p (operandWord a) := by
  let count := rowCutoff p
  let u := alignedCoefficient a.raw
  have e : a.raw.toNat.log2 < p.format.precision := (Nat.log2_lt nz).mpr bound
  have shift : count ≤ 55-a.raw.toNat.log2 := by
    cases p
    · change a.raw.toNat.log2 < 11 at e
      change 43 ≤ 55-a.raw.toNat.log2
      omega
    · change a.raw.toNat.log2 < 24 at e
      change 30 ≤ 55-a.raw.toNat.log2
      omega
    · change 0 ≤ 55-a.raw.toNat.log2
      omega
  have fact : 2^(55-a.raw.toNat.log2) = 2^(55-a.raw.toNat.log2-count) * 2^count := by
    rw [← Nat.pow_add, Nat.sub_add_cancel shift]
  have ueq : u = (a.raw.toNat * 2^(55-a.raw.toNat.log2-count)) * 2^count := by
    simp only [u, alignedCoefficient]
    rw [fact, Nat.mul_assoc]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, operandWord_nat a nz]
  change ((u >>> count) <<< count) % 2^58 = u
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, ueq, Nat.mul_div_cancel _ (Nat.two_pow_pos count)]
  rw [← ueq, Nat.mod_eq_of_lt]
  have := (alignedCoefficient_bounds a.raw nz).2
  dsimp [u]
  omega

private def operandPower (a : DivisionOperand) : Int :=
  a.weight+a.raw.toNat.log2-55

private theorem operandWord_value (a : DivisionOperand) (nz : a.raw.toNat ≠ 0) :
    ((operandWord a).toInt : Rat)*binaryScale (operandPower a) = a.magnitude := by
  have e : a.raw.toNat.log2 < 53 := (Nat.log2_lt nz).mpr a.raw.isLt
  have eq : ((55-a.raw.toNat.log2 : Nat) : Int)+operandPower a = a.weight := by
    dsimp [operandPower]
    omega
  have scale : ((2^(55-a.raw.toNat.log2) : Nat) : Rat) = binaryScale (55-a.raw.toNat.log2 : Nat) := by
    simp [binaryScale, Rat.zpow_natCast]
  rw [operandWord_int a nz, Rat.intCast_natCast]
  unfold alignedCoefficient
  rw [Rat.natCast_mul, scale, Rat.mul_assoc, ← binaryScale_add, eq]
  rfl

private theorem ratio_scale (a b : DivisionOperand) (an : a.raw.toNat ≠ 0) (bn : b.raw.toNat ≠ 0) :
    (((operandWord a).toInt : Rat)/((operandWord b).toInt : Rat))*
      binaryScale (operandPower a-operandPower b) = a.magnitude/b.magnitude := by
  let u := ((operandWord a).toInt : Rat)
  let v := ((operandWord b).toInt : Rat)
  let ae := operandPower a
  let be := operandPower b
  have eqA : u*binaryScale ae = a.magnitude := operandWord_value a an
  have eqB : v*binaryScale be = b.magnitude := operandWord_value b bn
  have sb := binaryScale_pos be
  have vp : 0 < v := Rat.intCast_pos.mpr (by have := (operandWord_bounds b bn).1; omega)
  have bp : 0 < b.magnitude := by rw [← eqB]; exact Rat.mul_pos vp sb
  have e := binaryScale_add (ae-be) be
  rw [show ae-be+be = ae by omega] at e
  have cq := Rat.div_mul_cancel (a := u) (b := v) (by grind)
  have cm := Rat.div_mul_cancel (a := a.magnitude) (b := b.magnitude) (by grind)
  change u/v*binaryScale (ae-be) = _
  grind

private def quotientExponent (a b : DivisionOperand) : Int :=
  operandPower a-operandPower b -
    (if (operandWord a).slt (operandWord b) then 1 else 0)

private theorem binade (a b : DivisionOperand) (an : a.raw.toNat ≠ 0) (bn : b.raw.toNat ≠ 0) :
    let e := operandPower a-operandPower b
    let m := (((operandWord a).toInt : Rat)/(operandWord b).toInt)*binaryScale e
    binaryScale (quotientExponent a b) ≤ m ∧ m < binaryScale (quotientExponent a b+1) := by
  let e := operandPower a-operandPower b
  let u := ((operandWord a).toInt : Rat)
  let v := ((operandWord b).toInt : Rat)
  let m := (u/v)*binaryScale e
  have ⟨ul, uh⟩ := operandWord_bounds a an
  have ⟨vl, vh⟩ := operandWord_bounds b bn
  have vp : 0 < v := Rat.intCast_pos.mpr (by omega)
  have scale := binaryScale_pos e
  have ltTwo : u/v < 2 := (Rat.div_lt_iff vp).mpr (by
    have h := Rat.intCast_lt_intCast.mpr (show (operandWord a).toInt < 2*(operandWord b).toInt by omega)
    simpa only [Rat.intCast_mul, Rat.intCast_ofNat] using h)
  have gtHalf : 1/2 < u/v := (Rat.lt_div_iff vp).mpr (by
    have h := Rat.intCast_lt_intCast.mpr (show (operandWord b).toInt < 2*(operandWord a).toInt by omega)
    simp only [Rat.intCast_mul, Rat.intCast_ofNat] at h
    change v < 2*u at h
    grind)
  have two : binaryScale 1 = 2 := by decide +kernel
  change binaryScale (quotientExponent a b) ≤ m ∧ m < binaryScale (quotientExponent a b+1)
  by_cases small : (operandWord a).slt (operandWord b) = true
  · have less : u < v := Rat.intCast_lt_intCast.mpr (BitVec.slt_iff_toInt_lt.mp small)
    have h := Rat.mul_lt_mul_of_pos_right ((Rat.div_lt_iff vp).mpr (show u < 1*v by grind)) scale
    have l := Rat.mul_lt_mul_of_pos_right gtHalf scale
    have es : binaryScale (e-1)*2 = binaryScale e := by
      rw [← two, ← binaryScale_add, Int.sub_add_cancel]
    simp only [quotientExponent, small, ite_true, Int.sub_add_cancel]
    change binaryScale (e-1) ≤ m ∧ m < binaryScale e
    change (1/2)*binaryScale e < m at l
    change (u/v)*binaryScale e < 1*binaryScale e at h
    dsimp [m] at *
    grind
  · have less : ¬(operandWord a).toInt < (operandWord b).toInt :=
      fun h => small (BitVec.slt_iff_toInt_lt.mpr h)
    have notSmall : v ≤ u := Rat.intCast_le_intCast.mpr (by omega)
    have cancel := Rat.div_mul_cancel (a := u) (b := v) (by grind)
    have ge : 1 ≤ u/v := Rat.le_of_mul_le_mul_right (by rw [cancel, Rat.one_mul]; exact notSmall) vp
    have l := Rat.mul_le_mul_of_nonneg_right ge (Rat.le_of_lt scale)
    have h := Rat.mul_lt_mul_of_pos_right ltTwo scale
    simp only [quotientExponent, small, Bool.false_eq_true, ite_false, Int.sub_zero]
    change binaryScale e ≤ m ∧ m < binaryScale (e+1)
    rw [binaryScale_add, two]
    dsimp [m] at *
    grind

/-- **Source:** Russinoff §§21.2–21.4 and the writeback policy of §14.3.
**Definition:** Compute and encode a finite quotient from normalized word registers.
**Rationale:** A quotient below the normal range either flushes or rounds directly on the
subnormal grid. The ordinary grid feeds the shared normal and overflow writeback policy.
**Formalization:** Preserve the sign of zero, snap to the selected grid once, and return the
rounded data and cumulative FPSCR together. -/
def finishWordOperands (p : Precision) (status : BitVec 32) (zeroSign : Bool)
    (a b : DivisionOperand) : Option (Result p.format) :=
  let f := p.format
  let negative := a.negative ^^ b.negative
  let ex := operandPower a-operandPower b
  let qex := quotientExponent a b
  let min := minNormalExponent f
  if a.raw.toNat = 0 ∨ b.raw.toNat = 0 then
    some ⟨packFields (zeroFields f zeroSign), status⟩
  else if qex < min then
    if status.getLsbD 24 && p != .half then
      some ⟨packFields (zeroFields f negative), status ||| 8⟩
    else
      let rounded := wordRoundAt p (roundingMode status) negative (operandWord a) (operandWord b)
        ex (min+1-f.precision)
      Radix8.encodeWord f negative rounded.value (if rounded.inexact then status ||| 24 else status)
  else
    let rounded := wordRoundAt p (roundingMode status) negative (operandWord a) (operandWord b)
      ex (qex+1-f.precision)
    Radix8.writeNormal p status negative rounded

/-- **Source:** Russinoff §21.4, the finite-case result and status of Theorem 21.1.
**Statement:** The radix-2 word datapath and its writeback agree with the Arm rounding and
encoding policy on finite decoded operands.
**Proof:** Recover the quotient magnitude and binade, apply the appropriate single-rounding
contract, and use the same normal, subnormal, flush, and overflow writeback rules.
**Formalization:** The format bounds are established by the encoded operand decoder. -/
theorem finishWordOperands_correct (p : Precision) (status : BitVec 32) (zeroSign : Bool)
    (a b : DivisionOperand) (capA : a.raw.toNat < 2^p.format.precision)
    (capB : b.raw.toNat < 2^p.format.precision) :
    finishWordOperands p status zeroSign a b = finish p status zeroSign (a.value/b.value) := by
  by_cases zero : a.raw.toNat=0 ∨ b.raw.toNat=0
  · have zv : a.value/b.value=0 := by
      rcases zero with za | zb
      · rw [Radix8.zeroValue a za]; simp [Rat.div_def]
      · rw [Radix8.zeroValue b zb]; simp [Rat.div_def]
    simp [finishWordOperands, zero, zv, finish_zero]
  have an : a.raw.toNat≠0 := by grind
  have bn : b.raw.toNat≠0 := by grind
  let f := p.format
  let ex := operandPower a-operandPower b
  let qex := quotientExponent a b
  let q := a.value/b.value
  let negative := a.negative ^^ b.negative
  let mag := (((operandWord a).toInt : Rat)/(operandWord b).toInt)*binaryScale ex
  have ⟨lo, hi⟩ := binade a b an bn
  change binaryScale qex ≤ mag at lo
  change mag < binaryScale (qex+1) at hi
  have mp : 0<mag := by have := binaryScale_pos qex; grind
  have magn : mag≠0 := by grind
  have val : q = if negative then -mag else mag := by
    rw [show mag = a.magnitude/b.magnitude from ratio_scale a b an bn]
    exact Radix8.signed_ratio a b bn
  have ab : q.abs = mag := by rw [val]; cases negative <;> simp [Rat.abs_of_nonneg (Rat.le_of_lt mp)]
  have qnz : q≠0 := by intro h; rw [h] at ab; simp at ab; grind
  have sg : decide (q<0) = negative := by rw [val]; cases negative <;> simp <;> grind
  have e : binaryExponent q = qex := by
    have normalized := exponent_of_interval mp lo hi
    simpa [binaryExponent, qnz, magn, ab, Rat.abs_of_nonneg (Rat.le_of_lt mp)] using normalized
  have tiny : q.abs < binaryScale (minNormalExponent f) ↔ qex < minNormalExponent f := by
    rw [ab]
    constructor
    · intro h
      by_cases k : qex < minNormalExponent f
      · exact k
      · have := binaryScale_le (minNormalExponent f) qex (by omega); grind
    · intro h
      exact Std.lt_of_lt_of_le hi (binaryScale_le _ _ (by omega))
  have fit : f.precision+1 ≤ 3*iterativeClocks p := by cases p <;> decide
  have one : ex ≤ qex+1 := by dsimp [ex, qex, quotientExponent]; split <;> omega
  have ⟨xl, xh⟩ := operandWord_bounds a an
  have ⟨dl, dh⟩ := operandWord_bounds b bn
  have rounding (grid : Int) (coarse : qex+1-(f.precision : Int) ≤ grid) :
      wordRoundAt p (roundingMode status) negative (operandWord a) (operandWord b) ex grid =
        roundGrid (roundingMode status) (binaryScale grid) q := by
    rw [val]
    exact wordRoundAt_correct p (roundingMode status) negative _ _
      (operandWord_align p a an capA) (operandWord_align p b bn capB)
      xl xh dl dh _ _ (by omega)
  change finishWordOperands p status zeroSign a b = finish p status zeroSign q
  unfold finishWordOperands finish
  dsimp only
  simp only [zero, qnz, ite_false, sg]
  change (if qex < minNormalExponent f then _ else _) =
    (if q.abs < binaryScale (minNormalExponent f) then _ else _)
  simp only [tiny]
  split
  · rename_i h
    have hv := rounding (minNormalExponent f+1-f.precision) (by omega)
    change _ = roundDenormal _ _ _ _ at hv
    rw [hv]
    rfl
  · have hv := rounding (qex+1-f.precision) (by omega)
    rw [← e] at hv
    change _ = roundPrecision _ _ _ at hv
    rw [e] at hv
    rw [hv]
    rfl

private def finiteWords (p : Precision) (status : BitVec 32) (negative : Bool)
    (x d : BitVec p.format.width) : Option (Result p.format) := do
  let a ← Radix8.decodeOperand p x
  let b ← Radix8.decodeOperand p d
  finishWordOperands p status negative a b

private theorem finiteWords_eq (p : Precision) : finiteWords p = Radix8.finiteReference p := by
  funext status negative x d
  unfold finiteWords Radix8.finiteReference
  rw [Radix8.decodeOperand_correct, Radix8.decodeOperand_correct]
  cases hx : Radix8.decodeOperand p x <;> cases hd : Radix8.decodeOperand p d
  all_goals try rfl
  rename_i a b
  have capA := Radix8.operand_coefficient_bound p x a hx
  have capB := Radix8.operand_coefficient_bound p d b hd
  exact finishWordOperands_correct p status negative a b capA capB

/-- **Source:** Russinoff §21.4, Theorem 21.1, the scalar instruction path.
**Definition:** Execute one binary16, binary32, or binary64 lane using radix-2 word feedback.
**Rationale:** Decode and handle exceptional input classes before taking the finite datapath.
**Formalization:** The same dispatcher as the radix-8 instruction uses the radix-2 finite callback. -/
def divideWords (p : Precision) (status : BitVec 32) (x d : BitVec p.format.width) :
    Option (Result p.format) :=
  Radix8.dispatch p (finiteWords p) status x d

/-- **Source:** Russinoff §21.4, Theorem 21.1, the scalar instruction path.
**Statement:** For all operand encodings and FPSCR inputs, the scalar radix-2 datapath returns
the Arm-reference data and cumulative FPSCR.
**Proof:** The exact finite quotient callback replaces the architectural finite operation in
the shared exception dispatcher.
**Formalization:** Equality includes NaN payloads, signed zeros, subnormals and all status flags. -/
theorem divideWords_correct (p : Precision) (status : BitVec 32) (x d : BitVec p.format.width) :
    divideWords p status x d = binary p .div status x d :=
  Radix8.dispatch_correct p (finiteWords p) (finiteWords_eq p) status x d

/-!
## Packing the instruction result

Packed division has two outputs with different notions of independence.
Each quotient belongs to its own lane, while the exception flags summarize
the entire instruction. A 64-bit vector holds two single-precision lanes or
four half-precision lanes.
[Single instruction, multiple data](https://en.wikipedia.org/wiki/Single_instruction,_multiple_data). Every lane receives the same incoming control settings.
The packed instruction joins the low flag bits from the scalar results
with the old FPSCR, so one lane can raise underflow while another raises
divide-by-zero. Each quotient word returns to its source lane. The
scalar path extracts only the low input word and zero-extends the scalar
result to the 64-bit output port. Double precision uses that scalar path.
-/

private abbrev ScalarDivide := (p : Precision) → BitVec 32 →
  BitVec p.format.width → BitVec p.format.width → Option (Result p.format)

private def packedSingle (lane : ScalarDivide) (r : BitVec 32) (x d : BitVec 64) :
    Option PackedResult := do
  let lower ← lane .single r (extractSingle x 0) (extractSingle d 0)
  let upper ← lane .single r (extractSingle x 1) (extractSingle d 1)
  let raised := lower.fpscr.setWidth 8 ||| upper.fpscr.setWidth 8
  pure ⟨upper.data ++ lower.data, mergeStatus r raised⟩

private def packedHalf (lane : ScalarDivide) (r : BitVec 32) (x d : BitVec 64) :
    Option PackedResult := do
  let q0 ← lane .half r (extractHalf x 0) (extractHalf d 0)
  let q1 ← lane .half r (extractHalf x 1) (extractHalf d 1)
  let q2 ← lane .half r (extractHalf x 2) (extractHalf d 2)
  let q3 ← lane .half r (extractHalf x 3) (extractHalf d 3)
  let raised := q0.fpscr.setWidth 8 ||| q1.fpscr.setWidth 8 ||| q2.fpscr.setWidth 8 ||| q3.fpscr.setWidth 8
  pure ⟨q3.data ++ q2.data ++ q1.data ++ q0.data, mergeStatus r raised⟩

private def runLanes (lane : ScalarDivide) (fmt : Precision) (vector : Bool)
    (status : BitVec 32) (x d : BitVec 64) : Option PackedResult :=
  let scalar := fun _ : Unit => do
    let result ← lane fmt status (x.setWidth fmt.format.width) (d.setWidth fmt.format.width)
    pure ⟨result.data.zeroExtend 64, result.fpscr⟩
  if vector then
    match fmt with
    | .half => packedHalf lane status x d
    | .single => packedSingle lane status x d
    | .double => scalar ()
  else scalar ()

/-- **Source:** Russinoff §§21.1 and 21.4, the architectural result of Theorem 21.1.
**Definition:** The packed reference executes the Arm scalar specification in each selected lane.
**Rationale:** The lanes share the initial control settings and accumulate result flags by OR.
**Formalization:** Double precision always follows the scalar lane layout. -/
def armDivisionReference (fmt : Precision) (vector : Bool)
    (status : BitVec 32) (x d : BitVec 64) : Option PackedResult :=
  runLanes (fun p r a b => binary p .div r a b) fmt vector status x d

/-- **Source:** Russinoff §§21.1 and 21.4, the radix-2 instruction of Theorem 21.1.
**Definition:** Execute the radix-2 divider on a scalar word or the selected lanes of a vector.
**Rationale:** Each active lane returns its result to the same position and contributes its flags.
**Formalization:** All arithmetic lanes use the finite-word radix-2 recurrence and configured clock counts. -/
def divideInstruction (fmt : Precision) (vector : Bool)
    (status : BitVec 32) (x d : BitVec 64) : Option PackedResult :=
  runLanes divideWords fmt vector status x d

/-- **Source:** Russinoff §21.4, Theorem 21.1.
**Statement:** Scalar and packed radix-2 instructions agree with the Arm reference on the
64-bit data word and complete FPSCR.
**Proof:** Substitute the proved scalar divider at every selected lane, then use the same
verified operand slicing, result packing and flag combination.
**Formalization:** This compares the model with the Chapter 14 Lean architectural reference. -/
theorem divideInstruction_correct (fmt : Precision) (vector : Bool)
    (status : BitVec 32) (x d : BitVec 64) :
    divideInstruction fmt vector status x d = armDivisionReference fmt vector status x d := by
  unfold divideInstruction armDivisionReference
  have equal : divideWords = (fun p r a b => binary p .div r a b) :=
    funext fun p => funext fun r => funext fun a => funext fun b => divideWords_correct p r a b
  rw [equal]

/-!
For a four-lane example, divide $3/2$ by $5/4$ in lane 0. Nearest-even
binary16 rounds $6/5$ to the word `0x3ccd` and sets inexact. Lane 1
divides one by zero and returns positive infinity, setting divide-by-zero.
Lane 2 preserves the result's negative zero. Lane 3 returns exactly two.
The packed output is `0x400080007c003ccd`, and the accumulated low
status word is `0x12`. This example combines a finite feedback path,
two early exceptional results and flag aggregation.
-/

/-- **Source:** Russinoff §§21.1 and 21.4, vector lane composition.
**Statement:** One packed half-precision operation returns the four documented lane
words and accumulates both inexact and divide-by-zero.
**Proof:** Evaluate the normal digit path and the exceptional lanes with nearest-even and
initially clear status.
**Formalization:** Compare both output ports as fixed-width words. -/
theorem packedHalf_example :
    (divideInstruction .half true 0 0x400080003c003e00 0x3c003c0000003d00).map
      (fun r => (r.data,r.fpscr)) = some (0x400080007c003ccd, 0x12) := by
  decide +kernel

end FormalArithmetic.Datapath.Radix2
