import FormalArithmetic.Datapath.DivisionInstruction

/-!
# The physical 64-bit result and the exception flag port

Suppose an earlier instruction raised divide-by-zero and the next division
is exact. The architectural status must still report the earlier exception.
That history can stay outside the divider. The unit receives the format,
flush-to-zero, default-NaN and rounding controls and returns a fresh
low-byte flag mask. The instruction ORs that mask into the
caller’s incoming FPSCR. To compare those interfaces, run the same operand
and rounding decisions twice, once with the original status and once with
only the control bits set. Raising a fixed low-byte exception preserves the
relation between the two status words at every point.
-/

namespace FormalArithmetic.Datapath.Radix8
open FormalArithmetic.Float FormalArithmetic.ISA.Arm

private def controlWord (fz dn : Bool) (mode : BitVec 2) : BitVec 32 :=
  (if fz then 0x01000000 else 0) ||| (if dn then 0x02000000 else 0) |||
  (if mode.getLsbD 1 then 0x00800000 else 0) ||| (if mode.getLsbD 0 then 0x00400000 else 0)

private def controls (r : BitVec 32) := controlWord (r.getLsbD 24) (r.getLsbD 25) (r.extractLsb' 22 2)
private def restored (initial flags : BitVec 32) := initial ||| (flags &&& 255)

private structure StatusAgreement (initial architecture unit : BitVec 32) : Prop where
  roundingLow : architecture.getLsbD 22=unit.getLsbD 22
  roundingHigh : architecture.getLsbD 23=unit.getLsbD 23
  flush : architecture.getLsbD 24=unit.getLsbD 24
  defaultNaN : architecture.getLsbD 25=unit.getLsbD 25
  accumulated : architecture=restored initial unit

private theorem initialAgreement (r : BitVec 32) : StatusAgreement r r (controls r) := by
  have a : (r.extractLsb' 22 2).getLsbD 0=r.getLsbD 22 := by simp
  have b : (r.extractLsb' 22 2).getLsbD 1=r.getLsbD 23 := by simp
  cases l : r.getLsbD 22 <;> cases u : r.getLsbD 23 <;> cases f : r.getLsbD 24 <;> cases n : r.getLsbD 25
  all_goals constructor <;> simp only [controls,controlWord,restored,a,b,l,u,f,n,Bool.false_eq_true,ite_false,ite_true]
  all_goals first | rfl | exact BitVec.or_zero.symm

private theorem StatusAgreement.raise {initial a b : BitVec 32} (h : StatusAgreement initial a b)
    (mask : BitVec 32) (low : mask &&& 255=mask) :
    StatusAgreement initial (a ||| mask) (b ||| mask) := by
  constructor
  · simp only [BitVec.getLsbD_or,h.roundingLow]
  · simp only [BitVec.getLsbD_or,h.roundingHigh]
  · simp only [BitVec.getLsbD_or,h.flush]
  · simp only [BitVec.getLsbD_or,h.defaultNaN]
  · rw [h.accumulated]
    simp only [restored,BitVec.and_or_distrib_right,low,BitVec.or_assoc]

private def liftResult {f : Format} (initial : BitVec 32) (value : Result f) : Result f :=
  ⟨value.data,restored initial value.fpscr⟩

private theorem encode_compare {initial a b : BitVec 32} (h : StatusAgreement initial a b)
    (f : Format) (neg : Bool) (v : Rat) :
    encodeWord f neg v a=(encodeWord f neg v b).map (liftResult initial) := by
  unfold encodeWord
  cases encodeFinite f neg v <;> simp [liftResult,h.accumulated]

private theorem finish_compare (p : Precision) {initial a b : BitVec 32} (h : StatusAgreement initial a b)
    (sign : Bool) (x : Rat) :
    finish p a sign x=(finish p b sign x).map (liftResult initial) := by
  have mode : roundingMode a=roundingMode b := by simp only [roundingMode,h.roundingLow,h.roundingHigh]
  unfold finish
  dsimp only
  simp only [mode,h.flush]
  by_cases z : x=0
  · simp only [z,ite_true,Option.map_some]; congr 2; exact h.accumulated
  simp only [z,ite_false]
  by_cases tiny : x.abs < binaryScale (minNormalExponent p.format)
  · simp only [tiny,ite_true]
    split
    · exact congrArg some (congrArg (fun status => (⟨_,status⟩ : Result _)) (h.raise 8 (by decide)).accumulated)
    · split
      · exact encode_compare (h.raise 24 (by decide)) _ _ _
      · exact encode_compare h _ _ _
  · simp only [tiny,ite_false]
    split
    · split <;> split
      all_goals first
        | exact congrArg some (congrArg (fun status => (⟨_,status⟩ : Result _)) (h.raise 20 (by decide)).accumulated)
        | exact encode_compare (h.raise 20 (by decide)) _ _ _
    · split
      · exact encode_compare (h.raise 16 (by decide)) _ _ _
      · exact encode_compare h _ _ _

private theorem flush_compare (p : Precision) {initial a b : BitVec 32} (h : StatusAgreement initial a b)
    (w : BitVec p.format.width) :
    (flushOperand p a w).1=(flushOperand p b w).1 ∧
      StatusAgreement initial (flushOperand p a w).2 (flushOperand p b w).2 := by
  unfold flushOperand
  rw [h.flush]; split
  · split
    · exact ⟨rfl,h⟩
    · exact ⟨rfl,h.raise 128 (by decide)⟩
  · exact ⟨rfl,h⟩

private theorem nan_compare {f : Format} {initial a b : BitVec 32} (h : StatusAgreement initial a b)
    (invalid : Bool) (ws : List (BitVec f.width)) :
    nanResult a invalid ws=(nanResult b invalid ws).map (liftResult initial) := by
  unfold nanResult; dsimp only; rw [h.defaultNaN]
  split
  · exact congrArg some (congrArg (fun status => (⟨_,status⟩ : Result _)) (h.raise 1 (by decide)).accumulated)
  · split
    · exact congrArg some (congrArg (fun status => (⟨_,status⟩ : Result _)) (h.raise 1 (by decide)).accumulated)
    · simp only [Option.map_map]
      apply congrArg (fun fn => Option.map fn _)
      funext w; exact congrArg (fun status => (⟨_,status⟩ : Result _)) h.accumulated

private theorem finite_compare (p : Precision) {initial a b : BitVec 32} (h : StatusAgreement initial a b)
    (neg : Bool) (x y : BitVec p.format.width) :
    finiteReference p a neg x y=(finiteReference p b neg x y).map (liftResult initial) := by
  unfold finiteReference
  cases (decodeFinite (unpackFields x)).map Prod.snd <;> cases (decodeFinite (unpackFields y)).map Prod.snd <;>
    first | rfl | exact finish_compare p h neg _

private def afterFlush (p : Precision) (s : BitVec 32) (x y : BitVec p.format.width) : Option (Result p.format) :=
  let ai := classify (unpackFields x) == .infinity
  let bi := classify (unpackFields y) == .infinity
  let az := classify (unpackFields x) == .zero
  let bz := classify (unpackFields y) == .zero
  let neg := (unpackFields x).negative ^^ ((unpackFields y).negative ^^ false)
  match nanResult s ((az && bz) || (ai && bi)) [x,y] with
  | some result => some result
  | none =>
    if ai then some ⟨packFields (infinityFields p.format neg),s⟩
    else if bz then some ⟨packFields (infinityFields p.format neg),s ||| 2⟩
    else if bi then some ⟨packFields (zeroFields p.format neg),s⟩
    else finiteReference p s neg x y

private theorem after_compare (p : Precision) {initial a b : BitVec 32} (h : StatusAgreement initial a b)
    (x y : BitVec p.format.width) :
    afterFlush p a x y=(afterFlush p b x y).map (liftResult initial) := by
  unfold afterFlush
  dsimp only; rw [nan_compare h]
  generalize nanResult (f:=p.format) b _ [x,y]=n
  cases n with
  | some r => rfl
  | none =>
    dsimp only [Option.map_none]
    split
    · exact congrArg some (congrArg (fun status => (⟨_,status⟩ : Result _)) h.accumulated)
    · split
      · exact congrArg some (congrArg (fun status => (⟨_,status⟩ : Result _)) (h.raise 2 (by decide)).accumulated)
      · split
        · exact congrArg some (congrArg (fun status => (⟨_,status⟩ : Result _)) h.accumulated)
        · exact finite_compare p h _ x y

private theorem status_compare (p : Precision) (r : BitVec 32) (x y : BitVec p.format.width) :
    divideWords p r x y=(divideWords p (controls r) x y).map (liftResult r) := by
  rw [divideWords_correct,divideWords_correct]
  let lhs1 := flushOperand p r x
  let rhs1 := flushOperand p (controls r) x
  let lhs2 := flushOperand p lhs1.2 y
  let rhs2 := flushOperand p rhs1.2 y
  have ⟨hx,hr⟩ := flush_compare p (initialAgreement r) x
  have ⟨hy,hr₂⟩ := flush_compare p hr y
  change lhs1.1=rhs1.1 at hx; change lhs2.1=rhs2.1 at hy
  change afterFlush p lhs2.2 lhs1.1 lhs2.1=(afterFlush p rhs2.2 rhs1.1 rhs2.1).map _
  rw [hx,hy]
  exact after_compare p hr₂ _ _

/-- **Source:** Russinoff §18.4 and Theorem 18.1, physical result ports.
**Definition:** A 64-bit result word and an independent byte of new exception flags.
**Rationale:** The caller merges new flags into its own cumulative status register.
**Formalization:** HP and SP results are zero-extended on the common data output. -/
structure DivisionWordResult where
  data : BitVec 64
  flags : BitVec 8
deriving DecidableEq, Repr

/-- **Source:** Russinoff Theorem 18.1, the fdiv8 operand, format and control interface.
**Definition:** Evaluate the radix-8 datapath from two 64-bit words and only the FZ, DN and two rounding control wires.
**Rationale:** Cumulative exception flags belong to the calling instruction.
**Formalization:** Format selects the low operand bits. The output exposes the common data width and low-byte flag port. -/
def division64 (p : Precision) (a b : BitVec 64) (fz dn : Bool) (mode : BitVec 2) : Option DivisionWordResult :=
  (divideWords p (controlWord fz dn mode) (a.setWidth p.format.width) (b.setWidth p.format.width)).map
    fun r => ⟨r.data.setWidth 64,r.fpscr.setWidth 8⟩

private theorem restore_byte (r flags : BitVec 32) : restored r flags=r ||| (flags.setWidth 8).setWidth 32 := by
  unfold restored
  apply congrArg (r ||| ·)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth]
  exact Nat.and_two_pow_sub_one_eq_mod flags.toNat 8

/-- **Source:** Russinoff Theorem 18.1, data equality and cumulative flags.
**Statement:** For all HP, SP and DP inputs the physical divider returns a result, its data equals the architectural data, and ORing its output flags into the input FPSCR gives exactly the architectural status.
**Proof:** Coupled executions preserve all control decisions while separating the incoming status from the newly raised low-byte flags. Apply totality and the certified word-to-instruction equivalence.
**Formalization:** Quantifies over arbitrary 64-bit ports and every initial 32-bit FPSCR, including previously raised flags. -/
theorem division64_correct (p : Precision) (a b : BitVec 64) (r : BitVec 32) :
    ∃ result spec,
      division64 p a b (r.getLsbD 24) (r.getLsbD 25) (r.extractLsb' 22 2)=some result ∧
      binary p .div r (a.setWidth p.format.width) (b.setWidth p.format.width)=some spec ∧
      result.data=spec.data.setWidth 64 ∧ r ||| result.flags.setWidth 32=spec.fpscr := by
  let x := a.setWidth p.format.width
  let y := b.setWidth p.format.width
  obtain ⟨value,unit,_⟩ := divideWords_total p (controls r) x y
  have eqn := status_compare p r x y
  rw [unit] at eqn
  refine ⟨⟨value.data.setWidth 64,value.fpscr.setWidth 8⟩,liftResult r value,?_,?_,rfl,?_⟩
  · change (divideWords p (controls r) x y).map _=_; rw [unit]; rfl
  · rw [←divideWords_correct]; exact eqn
  · exact (restore_byte r value.fpscr).symm

end FormalArithmetic.Datapath.Radix8
