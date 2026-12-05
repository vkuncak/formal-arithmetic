import FormalArithmetic.ISA.SSE

/-!
# Packed operands and the destination register

To see what an instruction writes, follow the same lane from both input
registers into the candidate result. An XMM register holds four
single-precision or two double-precision values. A YMM register holds twice
as many. Lane zero occupies the least significant bits in each register.

Now divide four single-precision ones by a vector whose low lane is zero
and whose other three lanes are one. With division by zero masked, the low
32 bits receive infinity and the other lanes all receive 1. Unmask the
exception and the old 128 destination bits survive together, even where the
quotients were exact. In both cases MXCSR records the division by zero.
The checked examples below expose this distinction in the actual register words.
-/

namespace FormalArithmetic.ISA.SSE
open FormalArithmetic.Float

/-- **Source:** Chapter 12, introduction and §12.2.
**Definition:** Extract one lane starting at bit width times the zero-based lane index.
**Rationale:** Packed instructions process like-numbered slices in parallel.
**Formalization:** A finite index addresses one of exactly n full lanes. -/
def readLane {w n : Nat} (word : BitVec (w*n)) (i : Fin n) : BitVec w :=
  word.extractLsb' (w*i.val) w

/-- **Source:** Chapter 12, introduction and §12.2.
**Definition:** Concatenate the lane words into a destination, with lane zero at the least significant end.
**Rationale:** Concatenation places independently computed result bits in their architectural positions.
**Formalization:** Structural recursion describes wiring. It introduces no timing assumptions. -/
def packLanes {w : Nat} : {n : Nat} → (Fin n → BitVec w) → BitVec (w*n)
  | 0, _ => 0
  | n+1, words => ((packLanes (fun i : Fin n => words i.succ)) ++ words 0).cast (by rw [Nat.mul_succ])

/-- **Source:** Chapter 12, §12.2.
**Statement:** Every lane read after packing equals the word supplied for that lane.
**Proof:** Split the index into the low lane and a successor. Extracting a successor discards exactly one low word before applying induction.
**Formalization:** The result holds for arbitrary lane width and count. -/
theorem readLane_pack {w n : Nat} (words : Fin n → BitVec w) (i : Fin n) :
    readLane (packLanes words) i = words i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [readLane, packLanes, BitVec.extractLsb'_cast, Fin.val_zero, Nat.mul_zero]
      exact BitVec.extractLsb'_append_eq_right
    · simp only [readLane, packLanes, BitVec.extractLsb'_cast, Fin.val_succ, Nat.mul_succ]
      rw [BitVec.extractLsb'_append_eq_of_le (Nat.le_add_left _ _), Nat.add_sub_cancel]
      exact ih (fun k => words k.succ) j

/-- **Source:** Chapter 12, §12.2.
**Statement:** Reassembling the lanes extracted from a packed input gives the complete original register.
**Proof:** Each register bit belongs to the lane given by division by the lane width, at the offset given by its remainder.
**Formalization:** The width is positive for every floating-point format. -/
theorem pack_readLane {w n : Nat} (hw : 0 < w) (word : BitVec (w*n)) :
    packLanes (readLane word) = word := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro k hk
  let i : Fin n := ⟨k/w, (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [Nat.mul_comm] using hk)⟩
  have he := congrArg (fun v : BitVec w => v.getLsbD (k%w)) (readLane_pack (readLane word) i)
  have rem := Nat.mod_lt k hw
  simpa only [readLane, BitVec.getLsbD_extractLsb', rem, decide_true, Bool.true_and,
    Nat.div_add_mod, i] using he

/-- **Source:** Chapter 12, XMM and YMM operand layouts.
**Definition:** Register width and floating-point precision choices for packed binary, FMA and square-root instructions.
**Rationale:** Both format and number of lanes determine the raw register layout.
**Formalization:** PS means packed single and PD means packed double. -/
inductive Layout where
  | xmmPS | xmmPD | ymmPS | ymmPD
  deriving DecidableEq, Repr

/-- **Source:** Chapter 12, introduction.
**Definition:** Floating-point format of one lane for a given register layout.
**Rationale:** The operand classes and final rounding use this precision.
**Formalization:** Select the existing Chapter 5 format. -/
abbrev Layout.format : Layout → Format
  | .xmmPS | .ymmPS => singleFormat
  | .xmmPD | .ymmPD => doubleFormat

/-- **Source:** Chapter 12, introduction.
**Definition:** Number of complete elements in the chosen register.
**Rationale:** XMM has 128 bits and YMM has 256 bits.
**Formalization:** The result register type has exactly the lane width times this count of bits. -/
abbrev Layout.count : Layout → Nat
  | .xmmPS => 4 | .xmmPD => 2 | .ymmPS => 8 | .ymmPD => 4

/-- **Source:** Chapter 12, §§12.2–12.5.
**Definition:** Packed operation with the architectural number of full-width input registers.
**Rationale:** Mask aggregation is common to binary, square-root, and fused instructions.
**Formalization:** Fused operands occur in factor, factor, addend order. -/
inductive PackedOp (width : Nat) where
  | binary (op : BinaryOp) (a b : BitVec width)
  | sqrt (a : BitVec width)
  | fma (a b c : BitVec width)

/-- **Source:** Chapter 12, §§12.2–12.5.
**Definition:** Feed the same-numbered input fields into the instruction's lane specification.
**Rationale:** The operand relationship is positional for every instruction arity.
**Formalization:** Return proposed data and both sets of new exception flags. -/
def laneOf (layout : Layout) (mxcsr : BitVec 16)
    (op : PackedOp (layout.format.width*layout.count)) (i : Fin layout.count) : Lane layout.format :=
  let operand := fun word => unpackFields (f := layout.format) (readLane word i)
  match op with
  | .binary kind a b => binaryLane kind mxcsr (operand a) (operand b)
  | .sqrt a => sqrtLane mxcsr (operand a)
  | .fma a b c => fmaLane mxcsr (operand a) (operand b) (operand c)

private theorem aggregate_mask {f : Format} (lanes : List (Lane f)) (field : Lane f → BitVec 6)
    (start mask : BitVec 6) :
    lanes.foldl (fun a l => a ||| field l) start &&& mask = 0 ↔
      start &&& mask = 0 ∧ ∀ l ∈ lanes, field l &&& mask = 0 := by
  induction lanes generalizing start with
  | nil => simp
  | cons l tail ih =>
    simp only [List.foldl_cons, ih, BitVec.and_or_distrib_right,
      List.mem_cons, forall_eq_or_imp]
    have splitMask : ((start &&& mask) ||| (field l &&& mask)) = 0 ↔
        start &&& mask = 0 ∧ field l &&& mask = 0 := BitVec.or_eq_zero_iff
    rw [splitMask]
    exact and_assoc

/-- **Source:** Chapter 12, §§12.2–12.5.
**Statement:** The packed write gate accepts exactly when every lane's pre- and post-computation exception flags are masked.
**Proof:** Distribute the unmasked-bit filter across the OR reduction, then apply both writeback gates.
**Formalization:** This version identifies an individual lane by its position in a register. -/
theorem writeback_all_masked {f : Format} {n : Nat} (mxcsr : BitVec 16)
    (lanes : Fin n → Lane f) :
    (writeback mxcsr (List.ofFn lanes)).2.isSome = true ↔
       ∀ i, ((lanes i).pre &&& ~~~(mxcsr.extractLsb' 7 6)) = 0 ∧
         ((lanes i).post &&& ~~~(mxcsr.extractLsb' 7 6)) = 0 := by
  have eqs : (writeback mxcsr (List.ofFn lanes)).2.isSome =
      decide ((writeback mxcsr (List.ofFn lanes)).2 = some ((List.ofFn lanes).map Lane.result)) := by
    unfold writeback
    dsimp only
    split <;> simp_all
    split <;> simp_all
  rw [eqs, decide_eq_true_iff, writeback_iff, aggregate_mask, aggregate_mask]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · rintro ⟨pre, post⟩ i
    exact ⟨pre.2 i, post.2 i⟩
  · intro all
    exact ⟨⟨BitVec.zero_and, fun i => (all i).1⟩, ⟨BitVec.zero_and, fun i => (all i).2⟩⟩

/-- **Source:** Chapter 12, §12.2.
**Definition:** A packed register update, its write enable, and the complete resulting MXCSR.
**Rationale:** A suppressed write retains the old destination bits while exception flags can change.
**Formalization:** The data field is the value after the instruction. -/
structure PackedResult (width : Nat) where
  destination : BitVec width
  enabled : Bool
  mxcsr : BitVec 16
  deriving DecidableEq, Repr

/-- **Source:** Chapter 12, §12.2.
**Definition:** Apply the existing two mask tests and materialize one packed register update.
**Rationale:** If either gate suppresses the write, retain the whole old destination. Otherwise encode and place every lane.
**Formalization:** The outer option makes unsuccessful finite encoding explicit. A masked-off write needs no encoding. -/
def commitPacked {f : Format} {n : Nat} (mxcsr : BitVec 16) (old : BitVec (f.width*n))
    (lanes : Fin n → Lane f) : Option (PackedResult (f.width*n)) :=
  let (status, candidate) := writeback mxcsr (List.ofFn lanes)
  if candidate.isNone then some ⟨old, false, status⟩
  else if valid : ∀ i, (lanes i).result.encode.isSome then
    some ⟨packLanes (fun i => (lanes i).result.encode.get (valid i)), true, status⟩
  else none

/-- **Source:** Chapter 12, §12.2.
**Statement:** Every trap at either architectural exception gate retains the entire old register, clears its write enable, and records precisely the status from the lane specification.
**Proof:** The absent list-level candidate selects the inhibited-write arm.
**Formalization:** This holds even if an unselected lane result would fail its finite-encoding check. -/
theorem commitPacked_trap {f : Format} {n : Nat} (mxcsr : BitVec 16)
    (old : BitVec (f.width*n)) (lanes : Fin n → Lane f)
    (h : (writeback mxcsr (List.ofFn lanes)).2 = none) :
    commitPacked mxcsr old lanes = some ⟨old, false, (writeback mxcsr (List.ofFn lanes)).1⟩ := by
  simp [commitPacked, h]

/-- **Source:** Chapter 12, §§12.2 and 12.5.
**Statement:** When the exception gates admit the destination and the produced lanes encode, every written lane has its proposed encoding and MXCSR has the specified status.
**Proof:** Construct the packed word by lane concatenation and apply the extraction theorem at every index.
**Formalization:** Validity is requested only for the selected operation's lane results. -/
theorem commitPacked_lanes {f : Format} {n : Nat} (mxcsr : BitVec 16)
    (old : BitVec (f.width*n)) (lanes : Fin n → Lane f)
    (admitWrite : (writeback mxcsr (List.ofFn lanes)).2.isSome)
    (enc : ∀ i, (lanes i).result.encode.isSome) :
    ∃ word, commitPacked mxcsr old lanes = some ⟨word, true, (writeback mxcsr (List.ofFn lanes)).1⟩ ∧
      ∀ i, (lanes i).result.encode = some (readLane word i) := by
  refine ⟨packLanes (fun i => (lanes i).result.encode.get (enc i)), ?_, ?_⟩
  · have hn : (writeback mxcsr (List.ofFn lanes)).2.isNone = false := by
      cases h : (writeback mxcsr (List.ofFn lanes)).2 <;> simp_all
    simp [commitPacked, hn, enc]
  · intro i
    rw [readLane_pack, Option.some_get]

/-- **Source:** Chapter 12, §§12.1–12.5.
**Definition:** Execute a packed instruction on raw XMM or YMM inputs.
**Rationale:** The lane masking rule and bit-slice layout together specify architectural writeback.
**Formalization:** Width and instruction arity are carried through the input and result types. -/
def executePacked (layout : Layout) (mxcsr : BitVec 16)
    (old : BitVec (layout.format.width*layout.count))
    (op : PackedOp (layout.format.width*layout.count)) : Option (PackedResult (layout.format.width*layout.count)) :=
  commitPacked mxcsr old (laneOf layout mxcsr op)

/-- **Source:** Chapter 12, §12.2.
**Statement:** For raw binary inputs the very same MXCSR update and write decision are obtained from the earlier packed binary specification on the extracted operand pairs.
**Proof:** Mapping the scalar binary operation over the input pairs gives the lane function pointwise.
**Formalization:** No condition on masks, operand words, layout, or old sticky flags. -/
theorem binary_spec (layout : Layout) (mxcsr : BitVec 16)
    (a b : BitVec (layout.format.width * layout.count)) (op : BinaryOp) :
    writeback mxcsr (List.ofFn (laneOf layout mxcsr (.binary op a b))) =
      packedBinary layout.format op mxcsr (List.ofFn (fun i => (readLane a i, readLane b i))) := by
  simp only [packedBinary, List.map_ofFn]
  rfl

private def xmmOnes : BitVec 128 := 0x3f8000003f8000003f8000003f800000
private def xmmDenominators : BitVec 128 := 0x3f8000003f8000003f80000000000000

-- Only the low denominator is zero. With the default masks, write four
-- lanes and raise ZE. With ZE unmasked, preserve every old bit.
example : executePacked .xmmPS 0x1f80 0 (.binary .div xmmOnes xmmDenominators) =
    some ⟨0x3f8000003f8000003f8000007f800000, true, 0x1f84⟩ := by decide +kernel
example : executePacked .xmmPS 0 0x12345678901234567890123456789012 (.binary .div xmmOnes xmmDenominators) =
    some ⟨0x12345678901234567890123456789012, false, 4⟩ := by decide +kernel

-- Each binary64 lane of the YMM argument holds four, whose square root is two.
example : executePacked .ymmPD 0x1f80 0
    (.sqrt 0x4010000000000000401000000000000040100000000000004010000000000000) =
    some ⟨0x4000000000000000400000000000000040000000000000004000000000000000, true, 0x1f80⟩ := by decide +kernel

end FormalArithmetic.ISA.SSE
