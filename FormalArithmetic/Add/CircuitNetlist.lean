import FormalArithmetic.Add.Circuit

/-!
# Shared netlists

A shared carry wire should appear once in a drawing, even if several
sum bits use it. Expanding a separate expression for each output can
hide that sharing. The netlist gives each distinct gate a wire number,
lists its dependencies first, and reuses that number for the same
operation on the same inputs. Its evaluator can compute that gate
once and send its value to every consumer.

The circuit equivalence theorems apply to the expression evaluator.
The shared evaluator gives the same outputs by `sharedNetlist_eval`.

## Read wires by their indices

Russinoff's §8.2 describes the prefix network as an acyclic graph.
`sharedNetlist` gives that graph representation at the level of
individual Boolean gates. For a half adder whose output requests
are the sum, carry, and sum again, the input nodes occupy indices 0
and 1. The XOR of those indices is node 2 and their AND is node 3.
The requests become the output list `[2, 3, 2]`, with both sum
outputs pointing at the same gate.

`Adder.netlist` requests the low-to-high sum wires before the
final carry. `Compressor.netlist` requests the sum bus and then
the unshifted carry bus, both low-to-high. `Netlist.eval` reads
the nodes in order, and `sharedNetlist_eval` proves the result
equals the original expression evaluation for every input
assignment. This gives a principled way to inspect fan-out. Count
the references to a node in the listing from `Netlist.toText`.

Build a four-column Kogge–Stone circuit and print its shared wires.
A gate line refers to earlier wire numbers. The output line lists
the four sum wires in increasing bit order and then the carry-out.

```lean
import FormalArithmetic.Add.CircuitNetlist

open FormalArithmetic.Add
#eval IO.println (Circuit.koggeStone 2).netlist.toText
#eval (Circuit.koggeStone 2).eval 0b0111 0b0001 false
```
-/

namespace FormalArithmetic.Add.Circuit

/-- **Source:** Russinoff, Chapter 8, §8.2, graph representation of a prefix adder.
**Definition:** A netlist node stores a primary input, a constant, or a gate with two incoming wires.
**Rationale:** Two gates can use an earlier wire by referring to its number.
**Formalization:** The references count from zero in dependency order. -/
inductive NetNode where
  | input (port : Input)
  | const (value : Bool)
  | and (a b : Nat)
  | or (a b : Nat)
  | xor (a b : Nat)
  deriving DecidableEq, Repr

/-- **Source:** Russinoff, Chapter 8, §8.2, graph representation of a prefix adder.
**Definition:** A netlist is an ordered array of nodes and the wire numbers for its outputs.
**Rationale:** An output can reuse any wire already computed by the circuit.
**Formalization:** Bus outputs appear from least significant to most significant. -/
structure Netlist where
  /-- Nodes are numbered by their array position. -/
  nodes : Array NetNode
  /-- The output wires, in the order requested by the builder. -/
  outputs : List Nat
  deriving Repr

private def reuseNode (node : NetNode) (nodes : Array NetNode) : Nat × Array NetNode :=
  match nodes.findIdx? (fun old => decide (old = node)) with
  | some i => (i, nodes)
  | none => (nodes.size, nodes.push node)

private def addWire (wire : Gate) (nodes : Array NetNode) : Nat × Array NetNode :=
  match wire with
  | .input port => reuseNode (.input port) nodes
  | .const value => reuseNode (.const value) nodes
  | .and a b =>
    let (a, nodes) := addWire a nodes
    let (b, nodes) := addWire b nodes
    reuseNode (.and a b) nodes
  | .or a b =>
    let (a, nodes) := addWire a nodes
    let (b, nodes) := addWire b nodes
    reuseNode (.or a b) nodes
  | .xor a b =>
    let (a, nodes) := addWire a nodes
    let (b, nodes) := addWire b nodes
    reuseNode (.xor a b) nodes

private def buildWires (wires : List Gate) (nodes : Array NetNode) : List Nat × Array NetNode :=
  match wires with
  | [] => ([], nodes)
  | wire :: rest =>
    let (i, nodes) := addWire wire nodes
    let (outputs, nodes) := buildWires rest nodes
    (i :: outputs, nodes)

/-- **Source:** Russinoff, Chapter 8, §8.2, graph representation of a prefix adder.
**Definition:** Convert a list of output expressions to a shared netlist.
**Rationale:** Identical gate operations on identical inputs share a node.
**Formalization:** Visit children before their parent and reuse any matching flat node. -/
def sharedNetlist (wires : List Gate) : Netlist :=
  let (outputs, nodes) := buildWires wires #[]
  ⟨nodes, outputs⟩

/-- **Source:** Russinoff, Chapter 8, Figures 8.5 and 8.9–8.12.
**Definition:** Extract an adder netlist with the sum bus followed by the final carry.
**Rationale:** All outputs use the same node table, preserving shared carry gates.
**Formalization:** Request sum columns below the adder width and append one output. -/
def Adder.netlist {w : Nat} (adder : Adder w) : Netlist :=
  sharedNetlist ((List.range w).map adder.sum ++ [adder.carry])

/-- **Source:** Russinoff, Chapter 8, Figure 8.4.
**Definition:** Extract a compressor netlist with the sum bus followed by the unshifted carry bus.
**Rationale:** Both buses read from the same set of column cells.
**Formalization:** Request both sets of width-`w` outputs in order. -/
def Compressor.netlist {w : Nat} (compressor : Compressor w) : Netlist :=
  sharedNetlist ((List.range w).map compressor.sum ++ (List.range w).map compressor.carry)

private def evalNode (inputs : Input → Bool) (known : Array Bool) : NetNode → Bool
  | .input port => inputs port
  | .const value => value
  | .and a b => known[a]?.getD false && known[b]?.getD false
  | .or a b => known[a]?.getD false || known[b]?.getD false
  | .xor a b => Bool.xor (known[a]?.getD false) (known[b]?.getD false)

private def evalNodes (inputs : Input → Bool) (nodes : Array NetNode) : Array Bool :=
  nodes.foldl (fun known node => known.push (evalNode inputs known node)) #[]

/-- **Source:** Russinoff, Chapter 8, §8.2, graph representation of a prefix adder.
**Definition:** Evaluate a netlist from primary input values.
**Rationale:** A dependency-ordered array evaluates each stored gate exactly once.
**Formalization:** Read the resulting bits at the output indices. A missing reference
defaults to false. Builders above emit only existing references. -/
def Netlist.eval (netlist : Netlist) (inputs : Input → Bool) : List Bool :=
  let known := evalNodes inputs netlist.nodes
  netlist.outputs.map (fun i => known[i]?.getD false)

private def refsBefore (i : Nat) : NetNode → Prop
  | .input _ | .const _ => True
  | .and a b | .or a b | .xor a b => a < i ∧ b < i

private theorem evalNode_congr (inputs : Input → Bool) (a b : Array Bool)
    (node : NetNode) (i : Nat) (refs : refsBefore i node)
    (same : ∀ j, j < i → a[j]? = b[j]?) : evalNode inputs a node = evalNode inputs b node := by
  cases node with
  | input _ | const _ => rfl
  | and _ _ | or _ _ | xor _ _ =>
    obtain ⟨left, right⟩ := refs
    simp only [evalNode, same _ left, same _ right]

private theorem evalNodes_push (inputs : Input → Bool) (nodes : Array NetNode) (node : NetNode) :
    evalNodes inputs (nodes.push node) =
      (evalNodes inputs nodes).push (evalNode inputs (evalNodes inputs nodes) node) := by
  simp only [evalNodes, Array.foldl_push]

private theorem evalNodes_size (inputs : Input → Bool) (nodes : Array NetNode) :
    (evalNodes inputs nodes).size = nodes.size := by
  exact Array.foldl_induction (fun i (known : Array Bool) => known.size = i) rfl
    (fun _ _ ih => by rw [Array.size_push, ih])

private def Preserves (nodes after : Array NetNode) : Prop :=
  nodes.size ≤ after.size ∧
    ∀ inputs i, i < nodes.size → (evalNodes inputs after)[i]? = (evalNodes inputs nodes)[i]?

private theorem preserves_self (nodes : Array NetNode) : Preserves nodes nodes :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

private theorem preserves_trans {a b c : Array NetNode} (ab : Preserves a b) (bc : Preserves b c) :
    Preserves a c := by
  refine ⟨Nat.le_trans ab.1 bc.1, ?_⟩
  intro inputs i hi
  rw [bc.2 inputs i (Nat.lt_of_lt_of_le hi ab.1), ab.2 inputs i hi]

private theorem preserves_push (nodes : Array NetNode) (node : NetNode) :
    Preserves nodes (nodes.push node) := by
  refine ⟨by simp, ?_⟩
  intro inputs i hi
  have h : i < (evalNodes inputs nodes).size := by rwa [evalNodes_size]
  rw [evalNodes_push, Array.getElem?_push_lt h, getElem?_pos (evalNodes inputs nodes) i h]

private def Good (nodes : Array NetNode) : Prop :=
  ∀ i (hi : i < nodes.size),
    refsBefore i nodes[i] ∧
      ∀ inputs, (evalNodes inputs nodes)[i]? = some (evalNode inputs (evalNodes inputs nodes) nodes[i])

private theorem good_push {nodes : Array NetNode} (good : Good nodes) (node : NetNode)
    (refs : refsBefore nodes.size node) : Good (nodes.push node) := by
  intro i hi
  have retained := preserves_push nodes node
  by_cases old : i < nodes.size
  · rw [Array.getElem_push_lt old]
    refine ⟨(good i old).1, ?_⟩
    intro inputs
    rw [retained.2 inputs i old, (good i old).2]
    rw [evalNode_congr inputs _ _ _ i (good i old).1
      (fun j hj => (retained.2 inputs j (Nat.lt_trans hj old)).symm)]
  · have last : i = nodes.size := by simp only [Array.size_push] at hi; omega
    subst i
    rw [Array.getElem_push_eq]
    refine ⟨refs, ?_⟩
    intro inputs
    calc
      (evalNodes inputs (nodes.push node))[nodes.size]? =
          some (evalNode inputs (evalNodes inputs nodes) node) := by
        rw [evalNodes_push]
        simpa only [evalNodes_size] using
          (Array.getElem?_push_size (xs := evalNodes inputs nodes)
            (x := evalNode inputs (evalNodes inputs nodes) node))
      _ = some (evalNode inputs (evalNodes inputs (nodes.push node)) node) :=
        congrArg some (evalNode_congr inputs _ _ _ nodes.size refs
          (fun j hj => (retained.2 inputs j hj).symm))

private theorem reuseNode_sound (node : NetNode) (nodes : Array NetNode) (good : Good nodes)
    (refs : refsBefore nodes.size node) :
    let (i, after) := reuseNode node nodes
    Preserves nodes after ∧ Good after ∧ i < after.size ∧
      ∀ inputs, (evalNodes inputs after)[i]? = some (evalNode inputs (evalNodes inputs nodes) node) := by
  cases found : nodes.findIdx? (fun old => decide (old = node)) with
  | some i =>
    simp only [reuseNode, found]
    obtain ⟨hi, same, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    refine ⟨preserves_self nodes, good, hi, ?_⟩
    intro inputs
    rw [(good i hi).2 inputs, of_decide_eq_true same]
  | none =>
    simp only [reuseNode, found]
    refine ⟨preserves_push nodes node, good_push good node refs, by simp, ?_⟩
    intro inputs
    rw [evalNodes_push]
    simpa only [evalNodes_size] using
      (Array.getElem?_push_size (xs := evalNodes inputs nodes)
        (x := evalNode inputs (evalNodes inputs nodes) node))

private def WireOK (wire : Gate) (nodes : Array NetNode) (result : Nat × Array NetNode) : Prop :=
  Preserves nodes result.2 ∧ Good result.2 ∧ result.1 < result.2.size ∧
    ∀ inputs, (evalNodes inputs result.2)[result.1]? = some (Gate.eval inputs wire)

private theorem wirePair_sound (a b : Gate) (nodes : Array NetNode)
    (ha : WireOK a nodes (addWire a nodes))
    (hb : WireOK b (addWire a nodes).2 (addWire b (addWire a nodes).2))
    (tag : Nat → Nat → NetNode) (wire : Gate)
    (refs : ∀ i j bound, i < bound → j < bound → refsBefore bound (tag i j))
    (value : ∀ inputs known i j,
      known[i]? = some (Gate.eval inputs a) → known[j]? = some (Gate.eval inputs b) →
      evalNode inputs known (tag i j) = Gate.eval inputs wire) :
    let (i, afterA) := addWire a nodes
    let (j, afterB) := addWire b afterA
    WireOK wire nodes (reuseNode (tag i j) afterB) := by
  cases ra : addWire a nodes with
  | mk i afterA =>
    rw [ra] at ha hb
    cases rb : addWire b afterA with
    | mk j afterB =>
      rw [rb] at hb
      obtain ⟨prevA, _, indexA, gateA⟩ := ha
      obtain ⟨prevB, goodB, indexB, gateB⟩ := hb
      have indexAB := Nat.lt_of_lt_of_le indexA prevB.1
      have shared := reuseNode_sound (tag i j) afterB goodB (refs i j _ indexAB indexB)
      cases sharedResult : reuseNode (tag i j) afterB with
      | mk k after =>
        rw [sharedResult] at shared
        obtain ⟨keep, good, index, evaluation⟩ := shared
        simp only [rb, sharedResult]
        refine ⟨preserves_trans prevA (preserves_trans prevB keep), good, index, ?_⟩
        intro inputs
        have evalA := (prevB.2 inputs i indexA).trans (gateA inputs)
        exact (evaluation inputs).trans (congrArg some (value inputs _ i j evalA (gateB inputs)))

private theorem addWire_sound (wire : Gate) (nodes : Array NetNode) (good : Good nodes) :
    WireOK wire nodes (addWire wire nodes) := by
  induction wire generalizing nodes with
  | input port => exact reuseNode_sound (.input port) nodes good trivial
  | const value => exact reuseNode_sound (.const value) nodes good trivial
  | and a b ia ib =>
    have ha := ia nodes good
    have hb := ib (addWire a nodes).2 ha.2.1
    exact wirePair_sound a b nodes ha hb .and (.and a b) (fun _ _ _ => And.intro)
      (fun inputs known i j hi hj => by simp only [evalNode, hi, hj, Option.getD_some, Gate.eval])
  | or a b ia ib =>
    have ha := ia nodes good
    have hb := ib (addWire a nodes).2 ha.2.1
    exact wirePair_sound a b nodes ha hb .or (.or a b) (fun _ _ _ => And.intro)
      (fun inputs known i j hi hj => by simp only [evalNode, hi, hj, Option.getD_some, Gate.eval])
  | xor a b ia ib =>
    have ha := ia nodes good
    have hb := ib (addWire a nodes).2 ha.2.1
    exact wirePair_sound a b nodes ha hb .xor (.xor a b) (fun _ _ _ => And.intro)
      (fun inputs known i j hi hj => by simp only [evalNode, hi, hj, Option.getD_some, Gate.eval])

private theorem buildWires_sound (wires : List Gate) (nodes : Array NetNode) (good : Good nodes) :
    let (outputs, after) := buildWires wires nodes
    Preserves nodes after ∧
      ∀ inputs, outputs.map (fun i => (evalNodes inputs after)[i]?.getD false) =
        wires.map (Gate.eval inputs) := by
  induction wires generalizing nodes with
  | nil => exact ⟨preserves_self nodes, fun _ => rfl⟩
  | cons wire rest ih =>
    have fresh := addWire_sound wire nodes good
    cases first : addWire wire nodes with
    | mk i afterFirst =>
      rw [first] at fresh
      obtain ⟨prev, goodFirst, index, evaluation⟩ := fresh
      have tail := ih afterFirst goodFirst
      cases remaining : buildWires rest afterFirst with
      | mk outputs after =>
        rw [remaining] at tail
        simp only [buildWires, first, remaining]
        refine ⟨preserves_trans prev tail.1, ?_⟩
        intro inputs
        simp only [List.map_cons, tail.1.2 inputs i index, evaluation inputs, Option.getD_some, tail.2]

/-- **Source:** Russinoff, Chapter 8, §8.2, graph representation of a prefix adder.
**Statement:** A shared netlist evaluates every requested output to the expression's value.
**Proof:** Compile inputs before their parent. Appending a node preserves earlier results,
and a reused node gives the same value as its operation on its two inputs.
**Formalization:** Maintain the dependency order and the value of each compiled output. -/
theorem sharedNetlist_eval (wires : List Gate) (inputs : Input → Bool) :
    (sharedNetlist wires).eval inputs = wires.map (Gate.eval inputs) := by
  have invariant := buildWires_sound wires #[] (by intro i hi; simp at hi)
  exact invariant.2 inputs

private def inputText : Input → String
  | .x i => s!"x[{i}]"
  | .y i => s!"y[{i}]"
  | .z i => s!"z[{i}]"
  | .carry => "cin"

private def nodeText : NetNode → String
  | .input port => s!"input {inputText port}"
  | .const value => s!"const {if value then 1 else 0}"
  | .and a b => s!"and {a} {b}"
  | .or a b => s!"or {a} {b}"
  | .xor a b => s!"xor {a} {b}"

/-- **Source:** Russinoff, Chapter 8, §8.2, graph representation of a prefix adder.
**Definition:** Write the circuit as one instruction per numbered wire, followed by the outputs.
**Rationale:** A diagram generator can read the gates and their dependencies directly.
**Formalization:** Use one line per gate and a final line beginning with `outputs`. -/
def Netlist.toText (netlist : Netlist) : String :=
  let nodes := netlist.nodes.toList.map nodeText
  let outputs := String.intercalate " " ("outputs" :: netlist.outputs.map toString)
  String.intercalate "\n" (nodes ++ [outputs])

end FormalArithmetic.Add.Circuit
