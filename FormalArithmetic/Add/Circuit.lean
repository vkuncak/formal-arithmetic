import FormalArithmetic.Add.CarrySave
import FormalArithmetic.Add.Lookahead
import FormalArithmetic.Add.ParallelPrefix

/-!
# Boolean circuits for addition

Knowing the value of an addition leaves the wiring undetermined.
The same carry may pass through a chain of gates or arrive from a
prefix tree. A circuit expression names the wire carrying a value as
an input, a constant or a gate with upstream wires. Assigning the
primary inputs and following these expressions evaluates the circuit.
Following the same dependencies in a drawing exposes any wire used by
more than one gate.

An adder circuit describes one sum wire per column and one outgoing
carry. A carry-save circuit describes two full-width buses. In the
carry-save interpretation the second bus has twice its usual weight.

## From a wiring choice to arithmetic

The Boolean expressions in `Gate` expose which wires feed each
gate. A circuit equality proof then closes in two steps. First
evaluate the gates for any assignment of inputs and show that the
outputs equal the earlier arithmetic implementation. Then apply
that implementation's weighted-sum theorem. For instance,
`ripple_eval` connects the explicit chain in Figure 8.5 to
`addCarry`, and `addCarry_correct` proves the exact total.
`carrySave_eval` does the same for the two buses in Figure 8.4.
The single-cell forms are covered by `halfAdder_eval` and
`fullAdder_eval` for Figures 8.1 and 8.3.

The four prefix circuits follow Figures 8.9 through 8.12 and use
the same evaluation interface as the ripple chain. Their individual
links are `ladnerFischer_eval`, `koggeStone_eval`,
`brentKung_eval`, and `hanCarlson_eval`. The separate
`lookahead_eval` theorem covers the expanded carry expressions.
Together the proofs let you change the chosen wiring while retaining
the same arithmetic interpretation of the sum and carry wires.
-/

namespace FormalArithmetic.Add.Circuit

/-- **Source:** Russinoff, Chapter 8, Figures 8.3–8.5.
**Definition:** A primary input is a bit of one operand or the incoming carry.
**Rationale:** The ports name circuit inputs independently of their values.
**Formalization:** Operand bit indices count upward from the least significant end. -/
inductive Input where
  | x (i : Nat)
  | y (i : Nat)
  | z (i : Nat)
  | carry
  deriving BEq, DecidableEq, Repr

/-- **Source:** Russinoff, Chapter 8, Figures 8.3–8.5.
**Definition:** A wire expression represents a primary input, a constant, or a Boolean gate.
**Rationale:** Each gate explicitly records the wires driving its inputs.
**Formalization:** Binary gates are AND, OR, and XOR. -/
inductive Gate where
  | input (port : Input)
  | const (value : Bool)
  | and (a b : Gate)
  | or (a b : Gate)
  | xor (a b : Gate)
  deriving BEq, Repr

/-- **Source:** Russinoff, Chapter 8, §8.1.
**Definition:** Evaluate a wire from assigned primary input values.
**Rationale:** Each gate applies its Boolean operation to the values driving its inputs.
**Formalization:** Recur structurally on the wire expression. -/
def Gate.eval (values : Input → Bool) : Gate → Bool
  | .input p => values p
  | .const b => b
  | .and a b => Gate.eval values a && Gate.eval values b
  | .or a b => Gate.eval values a || Gate.eval values b
  | .xor a b => Bool.xor (Gate.eval values a) (Gate.eval values b)

/-- **Source:** Russinoff, Chapter 8, Figure 8.1.
**Definition:** Build a half-adder cell from two input wires.
**Rationale:** The XOR and AND gates provide both output bits.
**Formalization:** Return the sum wire and then the carry wire. -/
def halfAdder (a b : Gate) : Gate × Gate := (.xor a b, .and a b)

/-- **Source:** Russinoff, Chapter 8, Lemma 8.1.
**Statement:** Evaluating the half-adder gates yields the arithmetic half-adder outputs.
**Proof:** Both sides evaluate the same two Boolean operations.
**Formalization:** The primary inputs may have any assignment. -/
theorem halfAdder_eval (values : Input → Bool) (a b : Gate) :
    let (sum, carry) := halfAdder a b
    (Gate.eval values sum, Gate.eval values carry) = Add.halfAdder (Gate.eval values a) (Gate.eval values b) :=
  rfl

/-- **Source:** Russinoff, Chapter 8, Figure 8.3.
**Definition:** Build a full-adder cell on three input wires.
**Rationale:** The sum is parity and the carry is majority.
**Formalization:** Return the sum expression followed by the carry expression. -/
def fullAdder (a b c : Gate) : Gate × Gate :=
  let propagate := Gate.xor a b
  (.xor propagate c, .or (.and a b) (.and propagate c))

private theorem majority_eq (a b c : Bool) :
    (a && b || Bool.xor a b && c) = (a && b || a && c || b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- **Source:** Russinoff, Chapter 8, Lemma 8.6.
**Statement:** The cell evaluates to the same sum and carry as the Boolean full adder.
**Proof:** Evaluate the corresponding parity and majority gates on both sides.
**Formalization:** The assignment of primary inputs is arbitrary. -/
theorem fullAdder_eval (values : Input → Bool) (a b c : Gate) :
    let (sum, carry) := fullAdder a b c
    (Gate.eval values sum, Gate.eval values carry) =
      Add.fullAdder (Gate.eval values a) (Gate.eval values b) (Gate.eval values c) :=
  by simp only [fullAdder, Gate.eval, Add.fullAdder, majority_eq]

private def wordInputs {w : Nat} (x y z : BitVec w) (carry : Bool) : Input → Bool
  | .x i => x.getLsbD i
  | .y i => y.getLsbD i
  | .z i => z.getLsbD i
  | .carry => carry

private def evalWord (values : Input → Bool) (wire : Nat → Gate) : (w : Nat) → BitVec w
  | 0 => 0
  | n + 1 => BitVec.cons (Gate.eval values (wire n)) (evalWord values wire n)

private theorem evalWord_getLsbD (values : Input → Bool) (wire : Nat → Gate) (w i : Nat)
    (hi : i < w) : (evalWord values wire w).getLsbD i = Gate.eval values (wire i) := by
  induction w with
  | zero => omega
  | succ w ih =>
    rw [evalWord, BitVec.getLsbD_cons]
    by_cases last : i = w
    · subst i
      rw [ite_eq_left rfl]
    · rw [ite_eq_right last, ih (by omega)]

/-- **Source:** Russinoff, Chapter 8, Figure 8.5 and §8.2.
**Definition:** A width-indexed adder has a sum bus and one carry-out wire.
**Rationale:** Sum and carry can be evaluated from the same operand inputs.
**Formalization:** The sum bus uses bit positions below `w`. -/
structure Adder (w : Nat) where
  /-- The wire for the sum at a column, counted from the least significant one. -/
  sum : Nat → Gate
  /-- The carry leaving the last column. -/
  carry : Gate

/-- **Source:** Russinoff, Chapter 8, §8.1, Figure 8.5.
**Definition:** Evaluate the sum bus and carry wire of an adder.
**Rationale:** Each wire receives the same operands and carry-in.
**Formalization:** Read precisely the first `w` sum wires. -/
def Adder.eval {w : Nat} (adder : Adder w) (x y : BitVec w) (cin : Bool) : BitVec w × Bool :=
  let values := wordInputs x y 0 cin
  (evalWord values adder.sum w, Gate.eval values adder.carry)

/-- **Source:** Russinoff, Chapter 8, §8.1, Figure 8.4.
**Definition:** A 3:2 compressor circuit has a sum bus and an unshifted carry bus.
**Rationale:** Independent full adders each supply one bit to both buses.
**Formalization:** Both buses use bit positions below `w`. -/
structure Compressor (w : Nat) where
  /-- The parity wire for each column. -/
  sum : Nat → Gate
  /-- The majority wire for each column. -/
  carry : Nat → Gate

/-- **Source:** Russinoff, Chapter 8, §8.1, Figure 8.4.
**Definition:** Evaluate both buses of a compressor circuit.
**Rationale:** Each column reads the same position from the three operand inputs.
**Formalization:** Return the two words in sum, carry order. -/
def Compressor.eval {w : Nat} (compressor : Compressor w) (x y z : BitVec w) :
    BitVec w × BitVec w :=
  let values := wordInputs x y z false
  (evalWord values compressor.sum w, evalWord values compressor.carry w)

/-- **Source:** Russinoff, Chapter 8, §8.1, Figure 8.4.
**Definition:** Build the carry-save compressor by instantiating one full-adder cell per bit.
**Rationale:** A cell's carry remains in its own column's carry bus.
**Formalization:** Read three primary input wires at each column. -/
def carrySave (w : Nat) : Compressor w :=
  let cell := fun i => fullAdder (.input (.x i)) (.input (.y i)) (.input (.z i))
  ⟨fun i => (cell i).1, fun i => (cell i).2⟩

/-- **Source:** Russinoff, Chapter 8, Lemma 8.7.
**Statement:** Evaluating the compressor circuit gives the same two words as vector compression.
**Proof:** At every position the vector gates and the cell give the same parity and majority.
**Formalization:** Prove the two word equalities by in-range bit extensionality. -/
theorem carrySave_eval {w : Nat} (x y z : BitVec w) :
    (carrySave w).eval x y z = Add.compress3 x y z := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq_iff.mpr <;> intro i hi
  · simp [Compressor.eval, carrySave, evalWord_getLsbD _ _ _ _ hi, fullAdder, Gate.eval,
      wordInputs, Add.compress3]
  · simp [Compressor.eval, carrySave, evalWord_getLsbD _ _ _ _ hi, fullAdder, Gate.eval,
      wordInputs, Add.compress3, majority_eq]

private def rippleCarry : Nat → Gate
  | 0 => .input .carry
  | i + 1 => (fullAdder (.input (.x i)) (.input (.y i)) (rippleCarry i)).2

private def fromCarry (w : Nat) (carry : Nat → Gate) : Adder w :=
  ⟨fun i => (fullAdder (.input (.x i)) (.input (.y i)) (carry i)).1, carry w⟩

/-- **Source:** Russinoff, Chapter 8, §8.1, Figure 8.5.
**Definition:** Build a ripple circuit by connecting each cell's carry-out to the next cell.
**Rationale:** The carry enters before the first column and leaves after the last.
**Formalization:** Index a carry wire by the number of columns preceding it. -/
def ripple (w : Nat) : Adder w :=
  fromCarry w rippleCarry

private theorem fromCarry_eval {w : Nat} (x y : BitVec w) (cin : Bool) (wire : Nat → Gate)
    (pairs : Nat → CarryPair)
    (carryEq : ∀ i, i ≤ w → Gate.eval (wordInputs x y 0 cin) (wire i) = carryApply (pairs i) cin) :
    (fromCarry w wire).eval x y cin = Add.addFromPrefixes x y cin pairs := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    change (evalWord _ _ w).getLsbD i = _
    rw [evalWord_getLsbD _ _ _ _ hi, addFromPrefixes_sumBit x y cin pairs i hi]
    simp only [fromCarry, fullAdder, Gate.eval, wordInputs, Add.fullAdder]
    rw [carryEq i (Nat.le_of_lt hi)]
  · exact carryEq w (Nat.le_refl w)

private theorem rippleCarry_eval {w : Nat} (x y : BitVec w) (cin : Bool) (i : Nat) :
    Gate.eval (wordInputs x y 0 cin) (rippleCarry i) =
      carryApply (carryBlock (wordCarryPairs x y) 0 i) cin := by
  induction i with
  | zero => simp [rippleCarry, Gate.eval, wordInputs, carryBlock, carryIdentity, carryApply]
  | succ i ih =>
    simp only [rippleCarry, fullAdder, Gate.eval, wordInputs, ih, carryBlock,
      carryApply_compose, Nat.zero_add, wordCarryPairs]
    generalize x.getLsbD i = p
    generalize y.getLsbD i = q
    generalize carryApply (carryBlock (wordCarryPairs x y) 0 i) cin = c
    cases p <;> cases q <;> cases c <;> rfl

private theorem result_unique {w : Nat} (a b : BitVec w × Bool)
    (h : a.1.toNat + 2 ^ w * a.2.toNat = b.1.toNat + 2 ^ w * b.2.toNat) : a = b := by
  rcases a with ⟨s, c⟩
  rcases b with ⟨t, d⟩
  have hs := s.isLt
  have ht := t.isLt
  cases c <;> cases d <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at h
  all_goals
    first
    | exfalso
      omega
    | have hst : s.toNat = t.toNat := by omega
      rw [BitVec.eq_of_toNat_eq hst]

/-- **Source:** Russinoff, Chapter 8, Figure 8.5 and Lemma 8.9.
**Statement:** The ripple circuit and the ripple algorithm produce identical outputs at every width.
**Proof:** The circuit follows the low-prefix carries, and the exact weighted sum and carry equation
uniquely determine the pair of outputs.
**Formalization:** Width zero passes the incoming carry directly to the output. -/
theorem ripple_eval {w : Nat} (x y : BitVec w) (cin : Bool) :
    (ripple w).eval x y cin = Add.addCarry x y cin := by
  rw [ripple, fromCarry_eval x y cin rippleCarry (carryBlock (wordCarryPairs x y) 0)
    (fun i _ => rippleCarry_eval x y cin i)]
  apply result_unique
  exact (addFromPrefixes_correct x y cin _ (fun _ _ => rfl)).symm.trans (addCarry_correct x y cin)

/-!
## Generate and propagate wires

A carry block has two outputs, generate and propagate. With block
outputs $(G,P)$ and incoming carry $c$, the carry-out wire computes
$G\lor(P\land c)$. Joining upper and lower blocks uses three gates:
an AND and OR for the new generate wire, and an AND for the new
propagate wire.

Each prefix topology below records its own wiring, including the choices
of earlier columns at each stage. Evaluation of a node commutes with
joining two blocks. This reduces proof of a whole circuit to the
corresponding recurrence for the topology.
-/

private abbrev GatePair := Gate × Gate

private def primaryPair (i : Nat) : GatePair :=
  let x := Gate.input (.x i)
  let y := Gate.input (.y i)
  (.and x y, .xor x y)

private def emptyPair : GatePair := (.const false, .const true)

private def joinPair (upper lower : GatePair) : GatePair :=
  (.or upper.1 (.and upper.2 lower.1), .and upper.2 lower.2)

private def applyPair (pair : GatePair) (cin : Gate) : Gate :=
  .or pair.1 (.and pair.2 cin)

private def evalPair (values : Input → Bool) (pair : GatePair) : CarryPair :=
  (Gate.eval values pair.1, Gate.eval values pair.2)

private theorem evalPair_join (values : Input → Bool) (upper lower : GatePair) :
    evalPair values (joinPair upper lower) =
      carryCompose (evalPair values upper) (evalPair values lower) := rfl

private def fromPairs (w : Nat) (pairs : Nat → GatePair) : Adder w :=
  fromCarry w (fun i => applyPair (pairs i) (.input .carry))

private theorem fromPairs_eval {w : Nat} (x y : BitVec w) (cin : Bool) (gates : Nat → GatePair)
    (pairs : Nat → CarryPair)
    (pairEq : ∀ i, i ≤ w → evalPair (wordInputs x y 0 cin) (gates i) = pairs i) :
    (fromPairs w gates).eval x y cin = addFromPrefixes x y cin pairs := by
  apply fromCarry_eval
  intro i hi
  rw [← pairEq i hi]
  rfl

private def fullPrefixes (node : Nat → GatePair) : Nat → GatePair
  | 0 => emptyPair
  | i + 1 => node i

private def lookPair : Nat → Nat → GatePair
  | _, 0 => emptyPair
  | lo, n + 1 => joinPair (lookPair (lo + 1) n) (primaryPair lo)

private theorem lookPair_eval {w : Nat} (x y : BitVec w) (cin : Bool) (lo n : Nat) :
    evalPair (wordInputs x y 0 cin) (lookPair lo n) = carryBlock (wordCarryPairs x y) lo n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    rw [lookPair, evalPair_join, ih]
    change carryCompose (carryBlock (wordCarryPairs x y) (lo + 1) n) (wordCarryPairs x y lo) = _
    rw [← carryBlock_singleton (wordCarryPairs x y) lo, carryBlock_append, Nat.add_comm 1 n]

/-- **Source:** Russinoff, Chapter 8, §8.1, carry lookahead.
**Definition:** Build the expanded generate and propagate gates for each low prefix.
**Rationale:** Each carry output depends on primary inputs through its own prefix expression.
**Formalization:** Join successive columns from the high end to expand the generated terms. -/
def lookahead (w : Nat) : Adder w :=
  fromPairs w (lookPair 0)

/-- **Source:** Russinoff, Chapter 8, §8.1, carry lookahead.
**Statement:** Evaluating the lookahead circuit gives the same output as the lookahead algorithm.
**Proof:** Each gate pair evaluates to the contiguous-block carry pair.
**Formalization:** Use the proof that the expanded algorithm returns the same block pair. -/
theorem lookahead_eval {w : Nat} (x y : BitVec w) (cin : Bool) :
    (lookahead w).eval x y cin = addLookahead x y cin := by
  apply fromPairs_eval
  intro i _
  rw [lookPair_eval, carryLookahead_eq]

private def ladnerPair : Nat → Nat → GatePair
  | 0, i => primaryPair i
  | d + 1, i =>
    let half := 2 ^ d
    let offset := i % (2 ^ (d + 1))
    if offset < half then ladnerPair d i
    else joinPair (ladnerPair d i) (ladnerPair d (i - offset + half - 1))

private theorem ladnerPair_eval {w : Nat} (x y : BitVec w) (cin : Bool) (d i : Nat) :
    evalPair (wordInputs x y 0 cin) (ladnerPair d i) = Add.ladnerFischer (wordCarryPairs x y) d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [ladnerPair, Add.ladnerFischer]
    by_cases lower : i % 2 ^ (d + 1) < 2 ^ d
    · simp only [ite_eq_left lower, ih]
    · simp only [ite_eq_right lower, evalPair_join, ih]

/-- **Source:** Russinoff, Chapter 8, Definition 8.5 and Figure 8.9.
**Definition:** Build the Ladner–Fischer circuit at width `2 ^ d`.
**Rationale:** Columns in the upper half of a group consume the same lower-half boundary node.
**Formalization:** Each carry wire uses its completed aligned prefix. -/
def ladnerFischer (d : Nat) : Adder (2 ^ d) :=
  fromPairs (2 ^ d) (fullPrefixes (ladnerPair d))

/-- **Source:** Russinoff, Chapter 8, Corollary 8.17.
**Statement:** The Ladner–Fischer circuit evaluates to the existing adder result.
**Proof:** Evaluation of each topology node follows the same recurrence as the adder.
**Formalization:** Assemble the two outputs from the evaluated nodes. -/
theorem ladnerFischer_eval (d : Nat) (x y : BitVec (2 ^ d)) (cin : Bool) :
    (ladnerFischer d).eval x y cin = addLadnerFischer d x y cin := by
  apply fromPairs_eval
  intro i _
  cases i with
  | zero => rfl
  | succ i => exact ladnerPair_eval x y cin d i

private def koggePair : Nat → Nat → GatePair
  | 0, i => primaryPair i
  | d + 1, i =>
    let half := 2 ^ d
    if i < half then koggePair d i
    else joinPair (koggePair d i) (koggePair d (i - half))

private theorem koggePair_eval {w : Nat} (x y : BitVec w) (cin : Bool) (d i : Nat) :
    evalPair (wordInputs x y 0 cin) (koggePair d i) = Add.koggeStone (wordCarryPairs x y) d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [koggePair, Add.koggeStone]
    by_cases lower : i < 2 ^ d
    · simp only [ite_eq_left lower, ih]
    · simp only [ite_eq_right lower, evalPair_join, ih]

/-- **Source:** Russinoff, Chapter 8, Definition 8.6 and Figure 8.10.
**Definition:** Build the Kogge–Stone circuit at width `2 ^ d`.
**Rationale:** A stage joins the previous windows at the current column and the stage offset.
**Formalization:** Skip the join when the lower window would start before the first column. -/
def koggeStone (d : Nat) : Adder (2 ^ d) :=
  fromPairs (2 ^ d) (fullPrefixes (koggePair d))

/-- **Source:** Russinoff, Chapter 8, Corollary 8.19.
**Statement:** The Kogge–Stone circuit evaluates to the existing adder result.
**Proof:** Evaluating the joined windows gives the topology's Boolean pair recurrence.
**Formalization:** Assemble the sum and outgoing carry from these evaluated pairs. -/
theorem koggeStone_eval (d : Nat) (x y : BitVec (2 ^ d)) (cin : Bool) :
    (koggeStone d).eval x y cin = addKoggeStone d x y cin := by
  apply fromPairs_eval
  intro i _
  cases i with
  | zero => rfl
  | succ i => exact koggePair_eval x y cin d i

private def brentReducePair : Nat → Nat → GatePair
  | 0, i => primaryPair i
  | d + 1, i =>
    if 2 ^ (d + 1) ∣ i + 1 then
      joinPair (brentReducePair d i) (brentReducePair d (i - 2 ^ d))
    else brentReducePair d i

private theorem brentReducePair_eval {w : Nat} (x y : BitVec w) (cin : Bool) (d i : Nat) :
    evalPair (wordInputs x y 0 cin) (brentReducePair d i) =
      brentKungReduce (wordCarryPairs x y) d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [brentReducePair, brentKungReduce]
    by_cases aligned : 2 ^ (d + 1) ∣ i + 1
    · simp only [ite_eq_left aligned, evalPair_join, ih]
    · simp only [ite_eq_right aligned, ih]

private def brentPair (d i : Nat) : GatePair :=
  let span := alignedSpan (i + 1) d
  let upper := brentReducePair d i
  if i < span then upper else joinPair upper (brentPair d (i - span))
termination_by i
decreasing_by
  have := alignedSpan_pos (i + 1) d
  dsimp [span] at *
  omega

private theorem brentPair_eval {w : Nat} (x y : BitVec w) (cin : Bool) (d i : Nat) :
    evalPair (wordInputs x y 0 cin) (brentPair d i) = Add.brentKung (wordCarryPairs x y) d i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [brentPair, Add.brentKung]
    by_cases whole : i < alignedSpan (i + 1) d
    · simp only [ite_eq_left whole, brentReducePair_eval]
    · have positive := alignedSpan_pos (i + 1) d
      simp only [ite_eq_right whole, evalPair_join, brentReducePair_eval,
        ih (i - alignedSpan (i + 1) d) (by omega)]

/-- **Source:** Russinoff, Chapter 8, Definition 8.7 and Figure 8.11.
**Definition:** Build the Brent–Kung circuit at width `2 ^ d`.
**Rationale:** Reduce at aligned endpoints, then distribute the completed prefixes.
**Formalization:** Select the preceding block by its shared aligned span. -/
def brentKung (d : Nat) : Adder (2 ^ d) :=
  fromPairs (2 ^ d) (fullPrefixes (brentPair d))

/-- **Source:** Russinoff, Chapter 8, Lemma 8.22.
**Statement:** The Brent–Kung circuit evaluates to the existing adder result.
**Proof:** The reduction and distribution circuits evaluate to the corresponding Boolean stages.
**Formalization:** Use the common sum-and-carry output assembly. -/
theorem brentKung_eval (d : Nat) (x y : BitVec (2 ^ d)) (cin : Bool) :
    (brentKung d).eval x y cin = addBrentKung d x y cin := by
  apply fromPairs_eval
  intro i _
  cases i with
  | zero => rfl
  | succ i => exact brentPair_eval x y cin d i

private def hanReducePair (k : Nat) : Nat → Nat → GatePair
  | 0, i => brentReducePair k i
  | d + 1, i =>
    if 2 ^ k ∣ i + 1 then
      if i < 2 ^ (k + d) then hanReducePair k d i
      else joinPair (hanReducePair k d i) (hanReducePair k d (i - 2 ^ (k + d)))
    else brentReducePair k i

private theorem hanReducePair_eval {w : Nat} (x y : BitVec w) (cin : Bool) (k d i : Nat) :
    evalPair (wordInputs x y 0 cin) (hanReducePair k d i) =
      hanCarlsonReduce (wordCarryPairs x y) k d i := by
  induction d generalizing i with
  | zero => exact brentReducePair_eval x y cin k i
  | succ d ih =>
    rw [hanReducePair, hanCarlsonReduce]
    by_cases aligned : 2 ^ k ∣ i + 1
    · simp only [ite_eq_left aligned]
      by_cases lower : i < 2 ^ (k + d)
      · simp only [ite_eq_left lower, ih]
      · simp only [ite_eq_right lower, evalPair_join, ih]
    · simp only [ite_eq_right aligned, brentReducePair_eval]

private def hanPair (k d i : Nat) : GatePair :=
  let span := alignedSpan (i + 1) k
  let upper := hanReducePair k (d - k) i
  if 2 ^ k ∣ i + 1 then upper
  else if i < span then upper else joinPair upper (hanPair k d (i - span))
termination_by i
decreasing_by
  have := alignedSpan_pos (i + 1) k
  dsimp [span] at *
  omega

private theorem hanPair_eval {w : Nat} (x y : BitVec w) (cin : Bool) (k d i : Nat) :
    evalPair (wordInputs x y 0 cin) (hanPair k d i) =
      Add.hanCarlson (wordCarryPairs x y) k d i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [hanPair, Add.hanCarlson]
    by_cases aligned : 2 ^ k ∣ i + 1
    · simp only [ite_eq_left aligned, hanReducePair_eval]
    · simp only [ite_eq_right aligned]
      by_cases whole : i < alignedSpan (i + 1) k
      · simp only [ite_eq_left whole, hanReducePair_eval]
      · have positive := alignedSpan_pos (i + 1) k
        simp only [ite_eq_right whole, evalPair_join, hanReducePair_eval,
          ih (i - alignedSpan (i + 1) k) (by omega)]

/-- **Source:** Russinoff, Chapter 8, Definition 8.8 and Figure 8.12.
**Definition:** Build the Han–Carlson circuit at width `2 ^ d`, with `k` initial reduction levels.
**Rationale:** Apply sliding windows at aligned endpoints and distribute the remaining prefixes.
**Formalization:** Use the same reduction and distribution indices as the Boolean implementation. -/
def hanCarlson (k d : Nat) : Adder (2 ^ d) :=
  fromPairs (2 ^ d) (fullPrefixes (hanPair k d))

/-- **Source:** Russinoff, Chapter 8, Lemma 8.25.
**Statement:** The Han–Carlson circuit evaluates to the existing adder result.
**Proof:** The three circuit stages evaluate to their respective Boolean stages.
**Formalization:** The arithmetic guarantee then applies under the existing hypothesis `k ≤ d`. -/
theorem hanCarlson_eval (k d : Nat) (x y : BitVec (2 ^ d)) (cin : Bool) :
    (hanCarlson k d).eval x y cin = addHanCarlson k d x y cin := by
  apply fromPairs_eval
  intro i _
  cases i with
  | zero => rfl
  | succ i => exact hanPair_eval x y cin k d i

end FormalArithmetic.Add.Circuit
