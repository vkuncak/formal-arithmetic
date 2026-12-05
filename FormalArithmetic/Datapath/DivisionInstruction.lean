import FormalArithmetic.Datapath.DivisionFinish

/-!
# From two operand words to a division instruction result

The same zero divisor calls for two different responses. With a finite
nonzero numerator it gives a signed infinity and raises divide-by-zero.
With a zero numerator it gives a NaN and raises invalid. Checking the pair
of decoded operands before entering the recurrence distinguishes these cases.
Chapter 14 specifies the priority of signaling NaNs, invalid operations and
quiet NaNs, as well as the returned payload and sign.

Finite operands reach the Chapter 18 coefficient decoder and normalized divider.
The decoder restores hidden bits and retains the signed zeros. The finite result
uses either the paired feedback clocks or the power-of-two shortcut and then
the before-rounding underflow test. The final correctness statement compares
both the output bits and every bit of the accumulated FPSCR with the AArch32
specification.
-/

namespace FormalArithmetic.Datapath.Radix8
open FormalArithmetic.Float FormalArithmetic.ISA.Arm

private def cl {f : Format} (w : BitVec f.width) := classify (unpackFields w)
private def signBit {f : Format} (w : BitVec f.width) := (unpackFields w).negative

/-- **Source:** Russinoff §§14.3 and 18.1, finite input preprocessing.
**Definition:** Replace a flushed subnormal operand by signed zero and record the input-denormal exception when the format requires it.
**Rationale:** Both inputs are processed before classification for noncomputational results.
**Formalization:** The result combines the operand word and updated status. -/
def flushOperand (p : Precision) (r : BitVec 32) (w : BitVec p.format.width) :
    BitVec p.format.width × BitVec 32 :=
  if r.getLsbD 24 && cl w == .denormal then
    (packFields (zeroFields p.format (signBit w)), if p == .half then r else r ||| 128)
  else (w,r)

/-- **Source:** Russinoff §§14.3 and 18.1, exceptional division results.
**Definition:** Choose signaling NaN, invalid-operation default NaN, or quiet NaN in architecture priority order.
**Rationale:** Payload selection and the invalid flag must both honor signaling and default-NaN controls.
**Formalization:** Returning no result lets the remaining operand classes proceed through division. -/
def nanResult {f : Format} (r : BitVec 32) (invalid : Bool)
    (words : List (BitVec f.width)) : Option (Result f) :=
  let copy := fun w => if r.getLsbD 25 then indefiniteNaN f else quietNaN w
  match words.find? (fun w => cl w == .signalingNaN) with
  | some w => some ⟨copy w,r ||| 1⟩
  | none =>
    if invalid then some ⟨indefiniteNaN f,r ||| 1⟩
    else (words.find? (fun w => cl w == .quietNaN)).map fun w => ⟨copy w,r⟩

/-- **Source:** Russinoff §§14.3 and 18.1, special operand processing.
**Definition:** Resolve input flushing and special cases, then invoke a supplied finite quotient datapath.
**Rationale:** Different scalar division implementations share this architectural exception priority and accumulated status.
**Formalization:** The callback receives the flushed operands, resulting status and exclusive-or zero sign. -/
def dispatch (p : Precision)
    (finiteCase : BitVec 32 → Bool → BitVec p.format.width → BitVec p.format.width → Option (Result p.format))
    (status : BitVec 32) (ain bin : BitVec p.format.width) : Option (Result p.format) :=
  let (a,r) := flushOperand p status ain
  let (b,r) := flushOperand p r bin
  let ai := cl a == .infinity
  let bi := cl b == .infinity
  let az := cl a == .zero
  let bz := cl b == .zero
  let neg := signBit a ^^ (signBit b ^^ false)
  match nanResult r ((az && bz) || (ai && bi)) [a,b] with
  | some result => some result
  | none =>
    if ai then some ⟨packFields (infinityFields p.format neg),r⟩
    else if bz then some ⟨packFields (infinityFields p.format neg),r ||| 2⟩
    else if bi then some ⟨packFields (zeroFields p.format neg),r⟩
    else finiteCase r neg a b

private def finiteWords (p : Precision) (r : BitVec 32) (neg : Bool)
    (a b : BitVec p.format.width) : Option (Result p.format) := do
  let u ← decodeOperand p a
  let v ← decodeOperand p b
  finishOperands p r neg u v

/-- **Source:** Russinoff §14.3, finite scalar division.
**Definition:** Round an exact quotient of two decoded finite values after exception processing.
**Rationale:** This independent reference isolates the contract that an implementation must satisfy.
**Formalization:** Optional decoding uses the Chapter 5 format and Chapter 14 writeback. -/
def finiteReference (p : Precision) (r : BitVec 32) (neg : Bool)
    (a b : BitVec p.format.width) : Option (Result p.format) := do
  let av ← (decodeFinite (unpackFields a)).map Prod.snd
  let bv ← (decodeFinite (unpackFields b)).map Prod.snd
  finish p r neg (av/bv)

private theorem finiteWords_eq (p : Precision) : finiteWords p=finiteReference p := by
  funext r neg a b
  unfold finiteWords finiteReference
  rw [decodeOperand_correct,decodeOperand_correct]
  cases decodeOperand p a <;> cases decodeOperand p b <;> simp [finishOperands_correct]

/-- **Source:** Russinoff §14.3 and Theorem 18.1, interface to finite-case result verification.
**Statement:** Any finite division callback matching exact division gives the architectural instruction when inserted in the common dispatcher.
**Proof:** Replace the callback by its reference and evaluate the top-level definition.
**Formalization:** The equality includes input flushing, NaN priority, the zero divisor, infinities and cumulative FPSCR state. -/
theorem dispatch_correct (p : Precision) (finiteCase) (correct : finiteCase=finiteReference p)
    (r : BitVec 32) (a b : BitVec p.format.width) :
    dispatch p finiteCase r a b=binary p .div r a b := by rw [correct]; rfl

/-- **Source:** Russinoff §§18.1–18.4, Theorem 18.1 and §14.3.
**Definition:** Evaluate the scalar floating-point division datapath on its two encoded operands and initial FPSCR.
**Rationale:** Exception selection precedes the coefficient datapath; ordinary finite values go through normalization, word recurrence or bypass, alignment and rounding.
**Formalization:** The data port has the instruction format width. All inherited and newly raised FPSCR bits are retained. -/
def divideWords (p : Precision) (r : BitVec 32) (a b : BitVec p.format.width) : Option (Result p.format) :=
  dispatch p (finiteWords p) r a b

/-- **Source:** Russinoff Theorem 18.1, scalar half-, single-, and double-precision division.
**Statement:** For all operand bit patterns and starting FPSCRs, the divider agrees with the AArch32 result and status specification.
**Proof:** The front-end exception policies agree by evaluation; on the numerical path, coefficient decoding and finite quotient writeback agree with exact signed division.
**Formalization:** Equality includes NaN payloads, signed zeros, normal and subnormal results, overflow selection, and cumulative exception flags. -/
theorem divideWords_correct (p : Precision) (r : BitVec 32) (a b : BitVec p.format.width) :
    divideWords p r a b = binary p .div r a b := by
  exact dispatch_correct p _ (finiteWords_eq p) r a b

/-- **Source:** Russinoff Theorem 18.1 and §14.3, architectural delivery.
**Statement:** Every encoded division instruction produces a concrete word and status matching the AArch32 result.
**Proof:** Transport totality of the architecture specification across the word-datapath equivalence theorem.
**Formalization:** Neither a finite-encoding admission hypothesis nor a nonzero-divisor restriction is required. -/
theorem divideWords_total (p : Precision) (r : BitVec 32) (a b : BitVec p.format.width) :
    ∃ result, divideWords p r a b = some result ∧ binary p .div r a b = some result := by
  obtain ⟨result,h⟩ := binary_total p .div r a b
  exact ⟨result,(divideWords_correct p r a b).trans h,h⟩

-- Binary16 cases cross the bypass, regular iteration, subnormal, and special paths.
#guard (divideWords .half 0 0x3E00 0x3D00).map (fun r => (r.data,r.fpscr)) = some (0x3CCD,16)
#guard (divideWords .half 0 0xBC00 0x4000).map (fun r => (r.data,r.fpscr)) = some (0xB800,0)
#guard (divideWords .half 0 1 0x4000).map (fun r => (r.data,r.fpscr)) = some (0,24)
#guard (divideWords .half 0 0x3C00 0x8000).map (fun r => (r.data,r.fpscr)) = some (0xFC00,2)

end FormalArithmetic.Datapath.Radix8
