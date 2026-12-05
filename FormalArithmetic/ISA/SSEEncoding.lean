import FormalArithmetic.ISA.PackedSSE

/-!
# From arithmetic results to register bits

A rational number is perfectly usable inside the specification even when no
single-precision word can hold it. This matters on the unmasked underflow
path, where the packed exception gate can inhibit the write. What must the
encoder guarantee on a write that *is* enabled? A normal result lies on its
precision grid, a gradually underflowed result lies on the subnormal grid,
and saturation selects the last normal encoding. Each of these facts
supplies a word for the selected lane. Combined with the mask test, they
show that every raw packed instruction modeled here produces a register and
status outcome, even when it preserves the old destination.
-/

namespace FormalArithmetic.ISA.SSE
open FormalArithmetic.Float

/-- **Source:** Chapters 5 and 12, §§12.4–12.5.
**Statement:** Any witnessed finite-field encoding supplies a destination word.
**Proof:** Map the successful encoder over field packing.
**Formalization:** The finite sign argument governs the zero case. -/
theorem finite_word {f : Format} {neg : Bool} {x : Rat}
    (h : ∃ fields, encodeFinite f neg x = some fields) :
    (Value.finite (f := f) neg x).encode.isSome := by
  obtain ⟨a,ha⟩ := h
  simp [Value.encode, ha]

/-- **Source:** Chapter 12, §12.5.
**Statement:** Either architectural overflow result has a destination encoding.
**Proof:** Infinity is already a word. On saturation use the all-ones finite significand.
**Formalization:** Both signs and every rounding-control selection are covered. -/
theorem overflow_encodes (f : Format) (mode : RoundingMode) (neg : Bool) :
    (overflowValue f mode neg).encode.isSome := by
  unfold overflowValue
  split
  · rfl
  · apply finite_word
    rw [maxNormal_eq_largestFinite]
    exact encodeFinite_largest f neg neg

/-- **Source:** Chapters 6 and 12, §§6.7 and 12.5.
**Statement:** If unrestricted precision rounding falls below the smallest normal, the original magnitude was already tiny.
**Proof:** A normal-range input stays above the lower boundary under unrestricted rounding.
**Formalization:** The contrapositive connects SSE's after-rounding test to the bounded input of the denormal encoder. -/
theorem tiny_input {f : Format} {p : Nat} {u : Rat} {m : RoundingMode} (hp : 0 < p)
    (tiny : (roundPrecision m p u).value.abs < binaryScale (1 - (f.bias : Int))) :
    u.abs < binaryScale (1 - (f.bias : Int)) := by
  apply Rat.not_le.mp
  intro normal
  have h := afterRoundingTiny_of_normal m u (1-(f.bias : Int)) p hp normal
  simp [isTiny, tiny] at h

private theorem tiny_unmasked_no_write (m pe : BitVec 6) (um : m.getLsbD 4 = false)
    (h : ((16 : BitVec 6) ||| pe) &&& ~~~m = 0) : False := by
  have flag := congrArg (fun v : BitVec 6 => v.getLsbD 4) h
  simp at flag um
  simp_all

/-- **Source:** Chapter 12, §12.5.
**Statement:** Whenever a finite numerical lane passes the post-computation mask test, its selected result has a concrete word encoding.
**Proof:** Split overflow, tiny and normal ranges. A passing tiny result either flushes to zero or rounds onto the denormal grid.
**Formalization:** Arithmetic precision may be narrower for a normal result. On the gradual-underflow path the rounding grid must be that of the storage format. -/
theorem postFinite_encodes (f : Format) (p : Nat) (mode : RoundingMode) (masks : BitVec 6)
    (ftz : Bool) (u : Rat) (hp : 0 < p) (wide : p ≤ f.precision)
    (gradual : (roundPrecision mode p u).value.abs < binaryScale (1-(f.bias : Int)) → p = f.precision)
    (h : (postFinite f p mode masks ftz u).2 &&& ~~~masks = 0) :
    (postFinite f p mode masks ftz u).1.encode.isSome := by
  let r := (roundPrecision mode p u).value
  by_cases high : maxNormal f < r.abs
  · simpa only [postFinite, high, ite_true, r] using overflow_encodes f mode (decide (u<0))
  by_cases tiny : r.abs < binaryScale (1-(f.bias : Int))
  · have pt := gradual tiny
    subst p
    by_cases um : masks.getLsbD 4 = false
    · exact False.elim (tiny_unmasked_no_write masks _ um (by simpa only [postFinite, high, ite_false,
        tiny, ite_true, um, Bool.not_false, r] using h))
    by_cases flush : ftz = true
    · simp only [postFinite, high, ite_false, tiny, ite_true, Bool.not_eq_true', um, flush, r]
      apply finite_word
      exact ⟨_, encodeFinite_zero _ _⟩
    · simp only [postFinite, high, ite_false, tiny, ite_true, Bool.not_eq_true', um, flush, r]
      apply finite_word
      exact encode_roundDenormal f mode _ u (tiny_input hp tiny)
  · simp only [postFinite, high, ite_false, tiny, r]
    apply finite_word
    apply encodeFinite_of_normalRange
    · exact precisionExact_mono _ wide (FormalArithmetic.Div.roundPrecision_output_exact mode p hp u)
    · exact Rat.not_lt.mp tiny
    · rw [← maxNormal_eq_largestFinite]
      exact Rat.not_lt.mp high

private def encodesIfMasked {f : Format} (mxcsr : BitVec 16) (lane : Lane f) : Prop :=
  lane.post &&& ~~~(mxcsr.extractLsb' 7 6) = 0 → lane.result.encode.isSome

private theorem bitsEncode {f : Format} (m : BitVec 16) (word : BitVec f.width) (pre post : BitVec 6) :
    encodesIfMasked m (⟨.bits word, pre, post⟩ : Lane f) := fun _ => rfl

private theorem zeroEncodes (f : Format) (m : BitVec 16) (neg : Bool) (pre post : BitVec 6) :
    encodesIfMasked m (⟨.finite neg 0, pre, post⟩ : Lane f) :=
  fun _ => finite_word ⟨_,encodeFinite_zero _ _⟩

private theorem roundedEncodes (f : Format) (m : BitVec 16) (u : Rat) (pre : BitVec 6) :
    let t := postFinite f f.precision (roundingMode (m.extractLsb' 13 2)) (m.extractLsb' 7 6) (m.getLsbD 15) u
    encodesIfMasked m (⟨t.1, pre, t.2⟩ : Lane f) :=
  fun h => postFinite_encodes f _ _ _ _ _ (by have := f.precision_ge; omega) (by omega) (fun _ => rfl) h

/-- **Source:** Chapter 12, §§12.3–12.5.
**Statement:** A scalar binary result passing its post-computation mask test has a destination word.
**Proof:** Resolve the non-arithmetic cases, then use the finite encoder for the exact operation.
**Formalization:** Both operands may have any encoding. -/
theorem binaryLane_encodes {f : Format} (m : BitVec 16) (op : BinaryOp) (a b : Fields f) :
    (binaryLane op m a b).post &&& ~~~(m.extractLsb' 7 6) = 0 → (binaryLane op m a b).result.encode.isSome := by
  change encodesIfMasked m _
  unfold binaryLane
  dsimp only
  repeat' first | with_reducible apply bitsEncode | with_reducible apply zeroEncodes | with_reducible apply roundedEncodes | split

/-- **Source:** Chapter 12, §§12.3–12.5.
**Statement:** A scalar square-root result passing its post-computation mask test has a destination word.
**Proof:** Encode the special results directly and apply the rounded-word result to the guarded root.
**Formalization:** Covers either sign, all input classes and all MXCSR controls. -/
theorem sqrtLane_encodes {f : Format} (m : BitVec 16) (a : Fields f) :
    (sqrtLane m a).post &&& ~~~(m.extractLsb' 7 6) = 0 → (sqrtLane m a).result.encode.isSome := by
  change encodesIfMasked m _
  unfold sqrtLane
  dsimp only
  repeat' first | with_reducible apply bitsEncode | with_reducible apply zeroEncodes | with_reducible apply roundedEncodes | split

/-- **Source:** Chapter 12, §§12.3–12.5.
**Statement:** A scalar fused result passing its post-computation mask test has a destination word.
**Proof:** Reduce each exceptional result to a known word and use the finite encoder on the once-rounded sum.
**Formalization:** The intermediate product needs no destination encoding. -/
theorem fmaLane_encodes {f : Format} (m : BitVec 16) (a b c : Fields f) :
    (fmaLane m a b c).post &&& ~~~(m.extractLsb' 7 6) = 0 → (fmaLane m a b c).result.encode.isSome := by
  change encodesIfMasked m _
  unfold fmaLane
  dsimp only
  repeat' first | with_reducible apply bitsEncode | with_reducible apply zeroEncodes | with_reducible apply roundedEncodes | split

/-- **Source:** Chapter 12, §§12.2–12.5.
**Statement:** Every architecturally admitted lane of a packed binary, square-root or fused operation has an encoding in its destination format.
**Proof:** Already encoded special results and signed zeros are immediate. All other results pass through the proved finite rounding encoder.
**Formalization:** No representability assumption on the caller's input words is needed. -/
theorem laneOf_encodes (layout : Layout) (m : BitVec 16) (op : PackedOp (layout.format.width * layout.count))
    (i : Fin layout.count) (h : (laneOf layout m op i).post &&& ~~~(m.extractLsb' 7 6) = 0) :
    (laneOf layout m op i).result.encode.isSome := by
  cases op with
  | binary kind a b => exact binaryLane_encodes _ _ _ _ h
  | sqrt a => exact sqrtLane_encodes _ _ h
  | fma a b c => exact fmaLane_encodes _ _ _ _ h

/-- **Source:** Chapter 12, §§12.2–12.5.
**Statement:** Every raw packed instruction produces an architectural register update. Traps retain the old register, and successful writes have an encoding for every lane.
**Proof:** Inspect the shared write gate. A passing gate masks every lane's post flags, so lane encoding and packing both succeed.
**Formalization:** Covers all operand bit patterns and all MXCSR values on XMM and YMM. -/
theorem executePacked_total (layout : Layout) (m : BitVec 16)
    (old : BitVec (layout.format.width * layout.count)) (op : PackedOp (layout.format.width * layout.count)) :
    ∃ out, executePacked layout m old op = some out := by
  let lanes := laneOf layout m op
  cases h : (writeback m (List.ofFn lanes)).2 with
  | none => exact ⟨_, commitPacked_trap m old lanes h⟩
  | some values =>
    have admitWrite : (writeback m (List.ofFn lanes)).2.isSome := by simp [h]
    have valid := (writeback_all_masked m lanes).mp admitWrite
    obtain ⟨_, written, _⟩ := commitPacked_lanes m old lanes admitWrite (fun i => laneOf_encodes layout m op i (valid i).2)
    exact ⟨_, written⟩

end FormalArithmetic.ISA.SSE
