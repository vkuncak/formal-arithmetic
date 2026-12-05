import FormalArithmetic.Datapath.DivisionResult

/-!
# Returning the finite quotient and FPSCR

Can a division return a normal number and still raise underflow? Let
$m=2^{-14}$ be the smallest binary16 normal and divide it by $1+2^{-10}$.
The exact quotient $1024m/1025$ lies strictly between the largest subnormal
and $m$. Rounding toward positive infinity returns $m$. Arm tests tininess
before this rounding, so it raises both underflow and inexact. This is
why the circuit keeps the aligned quotient exponent until the flags are
determined. In single or double precision, enabling flush-to-zero sends a
tiny pre-rounding result to signed zero and raises underflow.

For ordinary results the normal grid supplies the rounded significand. The final
test detects overflow after rounding. Depending on the mode and quotient sign,
overflow writes either infinity or the largest finite magnitude. Exception bits
are accumulated into the input FPSCR in every path.
-/

namespace FormalArithmetic.Datapath.Radix8
open FormalArithmetic.Float FormalArithmetic.ISA.Arm

/-- **Source:** Russinoff §§14.3 and 18.4, delivery of a finite result.
**Definition:** Pack the finite coefficient and exponent and return them with the specified status word.
**Rationale:** A shared output port permits distinct finite quotient circuits to use the same encoding policy.
**Formalization:** The zero sign is supplied separately from the rounded rational. -/
def encodeWord (f : Format) (negative : Bool) (v : Rat) (r : BitVec 32) : Option (Result f) :=
  (encodeFinite f negative v).map fun fields => ⟨packFields fields,r⟩

/-- **Source:** Russinoff §§14.3 and 18.4, normal and overflow delivery.
**Definition:** Write an already rounded normal-case result and update the overflow and inexact flags.
**Rationale:** Overflow direction determines whether the result is the largest finite value or signed infinity.
**Formalization:** This last stage accepts any verified source of a rounded value and its inexact flag. -/
def writeNormal (p : Precision) (r : BitVec 32) (neg : Bool) (v : Rounded) :
    Option (Result p.format) :=
  let f := p.format
  if maxNormal f < v.value.abs then
    let status := r ||| 20
    if roundingMode r == .nearestEven || roundingMode r == (if neg then .towardNegative else .towardPositive) then
      some ⟨packFields (infinityFields f neg),status⟩
    else encodeWord f neg (if neg then -maxNormal f else maxNormal f) status
  else encodeWord f neg v.value (if v.inexact then r ||| 16 else r)

/-- **Source:** Russinoff §§18.2–18.4, Theorem 18.1 and Lemmas 18.10–18.17.
**Definition:** Return the encoded finite-case division result together with accumulated exception flags.
**Rationale:** The normalized exponent selects the ordinary or subnormal grid before a single rounding of the quotient registers.
**Formalization:** Nonzero divisors take the verified radix-8 or bypass datapath; the zero coefficient fallback makes the finite callback total on rational inputs. -/
def finishOperands (p : Precision) (r : BitVec 32) (zeroSign : Bool) (a b : DivisionOperand) :
    Option (Result p.format) :=
  let f := p.format
  let neg := a.negative ^^ b.negative
  let ports := normalizePorts a b
  if a.raw.toNat=0 ∨ b.raw.toNat=0 then some ⟨packFields (zeroFields f zeroSign),r⟩
  else if ports.exponent < minNormalExponent f then
    if r.getLsbD 24 && p != .half then some ⟨packFields (zeroFields f neg),r ||| 8⟩
    else
      let v := roundPorts (roundingMode r) neg f.precision ports (minNormalExponent f+1-f.precision)
      encodeWord f neg v.value (if v.inexact then r ||| 24 else r)
  else
    let v := roundPorts (roundingMode r) neg f.precision ports (ports.exponent+1-f.precision)
    writeNormal p r neg v

/-- **Source:** Russinoff §§18.2 and 21.1, finite operand signs.
**Statement:** Exclusive-or of signs determines the sign of the quotient of finite decoded operands.
**Proof:** Inspect the four input signs and cancel the nonzero denominator.
**Formalization:** Magnitudes are interpreted at their individual, possibly subnormal, scales. -/
theorem signed_ratio (a b : DivisionOperand) (bn : b.raw.toNat ≠ 0) :
    a.value/b.value =
      if a.negative ^^ b.negative then -(a.magnitude/b.magnitude) else a.magnitude/b.magnitude := by
  have bp := Rat.mul_pos (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero bn)) (binaryScale_pos b.weight)
  change 0<b.magnitude at bp
  have p := Rat.div_mul_cancel (a:=a.magnitude) (b:=b.magnitude) (by grind)
  change (if a.negative then -a.magnitude else a.magnitude)/(if b.negative then -b.magnitude else b.magnitude)=_
  cases a.negative <;> cases b.negative <;> simp only [Bool.false_eq_true,ite_false,Bool.false_xor,
    Bool.true_xor,Bool.not_false,Bool.not_true,ite_true] <;> try rfl
  all_goals
    have c1 := Rat.div_mul_cancel (a:=a.magnitude) (b := -b.magnitude) (by grind)
    have c2 := Rat.div_mul_cancel (a:= -a.magnitude) (b := b.magnitude) (by grind)
    have c3 := Rat.div_mul_cancel (a:= -a.magnitude) (b := -b.magnitude) (by grind)
    grind

/-- **Source:** Russinoff §§5.1 and 18.1, signed-zero input.
**Statement:** An all-zero restored coefficient denotes rational zero with either stored sign.
**Proof:** Substitute the coefficient and inspect the sign bit.
**Formalization:** The zero sign remains available to the instruction separately. -/
theorem zeroValue (a : DivisionOperand) (z : a.raw.toNat=0) : a.value=0 := by
  unfold DivisionOperand.value; rw [z]; cases a.negative <;> simp

/-- **Source:** Russinoff Theorem 18.1, finite-case output, with the before-rounding tininess policy of §14.3.
**Statement:** The finite datapath returns the same result bits and FPSCR as rounding the exact signed mathematical quotient.
**Proof:** The normalized ratio lies in one binade. Its exponent therefore selects both the correct tininess branch and the rounding grid; the rounded words and inexact bit then drive the same writeback.
**Formalization:** Quantifies over all three formats, both signs, all rounding modes and all FPSCR settings. -/
theorem finishOperands_correct (p : Precision) (r : BitVec 32) (zeroSign : Bool) (a b : DivisionOperand) :
    finishOperands p r zeroSign a b = finish p r zeroSign (a.value/b.value) := by
  by_cases z : a.raw.toNat=0 ∨ b.raw.toNat=0
  · have zv : a.value/b.value=0 := by
      rcases z with za|zb
      · rw [zeroValue a za]; simp [Rat.div_def]
      · rw [zeroValue b zb]; simp [Rat.div_def]
    simp [finishOperands,z,zv,finish_zero]
  have an : a.raw.toNat≠0 := by grind
  have bn : b.raw.toNat≠0 := by grind
  let f := p.format
  let ports := normalizePorts a b
  let x : Rat := 8*(ports.input.toNat : Rat)/2^67
  let d : Rat := (ports.divisor.toNat : Rat)/2^67
  let q := a.value/b.value
  let neg := a.negative ^^ b.negative
  let mag := (x/d)*binaryScale ports.exponent
  have ⟨dl,dh,xl,xh,he⟩ := normalizePorts_correct a b an bn
  change 1/2≤d at dl; change d<1 at dh; change d≤x at xl; change x<2*d at xh
  change mag=a.magnitude/b.magnitude at he
  have hp := binaryScale_pos ports.exponent
  have dp : 0<d := by grind
  have ratCancel := Rat.div_mul_cancel (a:=x) (b:=d) (by grind)
  have lower : 1≤x/d := Rat.le_of_mul_le_mul_right (by rw [ratCancel,Rat.one_mul]; exact xl) dp
  have upper : x/d<2 := (Rat.div_lt_iff dp).mpr (by grind)
  have lo : binaryScale ports.exponent≤mag := by
    simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right lower (Rat.le_of_lt hp)
  have hi : mag < binaryScale (ports.exponent+1) := by
    rw [binaryScale_add, show binaryScale 1=2 by rfl, Rat.mul_comm _ 2]
    exact Rat.mul_lt_mul_of_pos_right upper hp
  have mp : 0<mag := by grind
  have magn : mag≠0 := by grind
  have val : q = if neg then -mag else mag := by rw [he]; exact signed_ratio a b bn
  have ab : q.abs = mag := by rw [val]; cases neg <;> simp [Rat.abs_of_nonneg (Rat.le_of_lt mp)]
  have qnz : q≠0 := by intro h; rw [h] at ab; simp at ab; grind
  have sg : decide (q<0) = neg := by rw [val]; cases neg <;> simp <;> grind
  have ex : binaryExponent q=ports.exponent := by
    have e := exponent_of_interval mp lo hi
    simpa [binaryExponent,qnz,magn,ab,Rat.abs_of_nonneg (Rat.le_of_lt mp)] using e
  have tiny : q.abs < binaryScale (minNormalExponent f) ↔ ports.exponent < minNormalExponent f := by
    rw [ab]; constructor
    · intro h
      by_cases hE : ports.exponent < minNormalExponent f
      · exact hE
      · have := binaryScale_le (minNormalExponent f) ports.exponent (by omega); grind
    · intro h
      exact Std.lt_of_lt_of_le hi (binaryScale_le _ _ (by omega))
  have width : f.precision ≤ 54 := by cases p <;> decide
  have rp (g : Int) (gc : ports.exponent+1-(f.precision : Int) ≤ g) :
      roundPorts (roundingMode r) neg f.precision ports g=roundGrid (roundingMode r) (binaryScale g) q := by
    rw [val]; apply roundPorts_correct _ _ _ _ _ x d dl dh (by grind) xh width rfl _ gc
    dsimp [x]; grind
  change finishOperands p r zeroSign a b=finish p r zeroSign q
  unfold finishOperands finish
  dsimp only
  simp only [z,qnz,ite_false,sg]
  change (if ports.exponent < minNormalExponent f then _ else _) =
    (if q.abs < binaryScale (minNormalExponent f) then _ else _)
  simp only [tiny]
  split
  · rename_i h
    have hv := rp (minNormalExponent f+1-f.precision) (by omega)
    change _ = roundDenormal _ _ _ _ at hv
    rw [hv]; rfl
  · have hv := rp (ports.exponent+1-f.precision) (by omega)
    rw [←ex] at hv
    change _ = roundPrecision _ _ _ at hv
    rw [ex] at hv
    rw [hv]; rfl

end FormalArithmetic.Datapath.Radix8
