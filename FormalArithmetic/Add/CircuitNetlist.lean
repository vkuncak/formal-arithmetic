import FormalArithmetic.Add.Circuit

/-!
# Shared netlists

A netlist stores each distinct gate once and refers to wires by number.
The nodes are listed in dependency order. When the same operation on the
same input wires occurs in a second expression, the exporter returns the
existing wire number. This lets a drawing show fan-out as several edges
from one gate and lets the netlist evaluator compute that gate once.

The circuit equivalence theorems apply to the expression evaluator. The
regression suite also compares the shared evaluator with those expressions.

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
  deriving BEq, Repr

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
  match nodes.findIdx? (· == node) with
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

/-- **Source:** Russinoff, Chapter 8, §8.2, graph representation of a prefix adder.
**Definition:** Evaluate a netlist from primary input values.
**Rationale:** A dependency-ordered array evaluates each stored gate exactly once.
**Formalization:** Read the resulting bits at the output indices. A missing reference
defaults to false. Builders above emit only existing references. -/
def Netlist.eval (netlist : Netlist) (inputs : Input → Bool) : List Bool :=
  let known := netlist.nodes.foldl (fun known node => known.push (evalNode inputs known node)) #[]
  netlist.outputs.map (fun i => known[i]?.getD false)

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
