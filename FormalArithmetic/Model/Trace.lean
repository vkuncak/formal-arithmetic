import FormalArithmetic.Model.Language

set_option autoImplicit false

/-!
# Registers and clock edges

The easiest way to distinguish a wire from a register is to ask when its
value is visible. In a two-register swap, each register must sample the old
value of the other. Both new values appear together after the clock edge.
This is why listing one next-state driver first gives it no priority over
another. Each driver sees the same old registers and the inputs sampled for
that edge.

A trace makes this timing available to a proof. State zero contains the
initial register values. Input sample $t$ drives the transition from state
$t$ to $t+1$. An observation reads the registers at a chosen state, even
when only a few digits of a quotient have been computed. An enable fits
the same description. A multiplexer selects either the new value or the
old value to feed back into the register.

A clocked block combines a list of next-state drivers with output
expressions. Each lowers to a finite combinational graph over inputs and
register outputs. A register breaks a feedback path at the clock edge,
allowing evaluation of one state transition from the previous one.
-/

namespace FormalArithmetic.Model

/-- **Source:** Chapter 15, following the register and word types of §§15.1–15.4.
**Definition:** A finite sequence of wires indexed by the sequence of their types.
**Rationale:** The layout fixes each register driver or output port and its width.
**Formalization:** The same inductive sequence holds either expression trees or graphs. -/
inductive Ports (Wire : Ty → Type) : List Ty → Type where
  | nil : Ports Wire []
  | cons {τ : Ty} {rest : List Ty} (wire : Wire τ) (tail : Ports Wire rest) :
      Ports Wire (τ :: rest)

/-- **Source:** Chapter 15, word and register expressions.
**Definition:** Transform every driver while preserving its port type.
**Rationale:** The circuit uses the same numbering and types as the source block.
**Formalization:** Recurse over the finite typed port sequence. -/
def Ports.map {Wire Graph : Ty → Type} {shape : List Ty}
    (transform : ∀ τ, Wire τ → Graph τ) : Ports Wire shape → Ports Graph shape
  | .nil => .nil
  | .cons wire tail => .cons (transform _ wire) (tail.map transform)

/-- **Source:** Chapter 15, word and register expressions.
**Definition:** Evaluate the drivers to obtain one value for every port.
**Rationale:** Each driver sees the same snapshot of its input wires.
**Formalization:** Build a typed environment in port order. -/
def Ports.eval {Wire : Ty → Type} {shape : List Ty}
    (value : ∀ τ, Wire τ → τ.denote) : Ports Wire shape → Env shape
  | .nil => Env.empty
  | .cons wire tail => Env.push (value _ wire) (tail.eval value)

private theorem Ports.eval_map {Wire Graph : Ty → Type} {shape : List Ty}
    (ports : Ports Wire shape) (f : ∀ τ, Wire τ → Graph τ)
    (g : ∀ τ, Graph τ → τ.denote) :
    ((ports.map f).eval g : Env shape) = (ports.eval (fun τ wire => g τ (f τ wire)) : Env shape) := by
  induction ports with
  | nil => rfl
  | cons wire tail ih =>
    simp only [map, eval, ih]

/-- **Source:** Chapter 15, a synchronous interpretation of selected RAC datapaths.
**Definition:** A clocked source block with an initial state, one expression per next register,
and output expressions.
**Rationale:** Each next-state expression sees the same old registers followed by the
sampled inputs, while an observation sees the state stored at its edge.
**Formalization:** The port lists enforce a complete register write and the output layout. -/
structure RegisterProgram (inputs registers outputs : List Ty) where
  initial : Env registers
  next : Ports (Expr (registers ++ inputs)) registers
  observe : Ports (Expr registers) outputs

/-- **Source:** Chapter 15, interpretation of a clocked block.
**Definition:** A word-level sequential circuit with explicit next-state and output graphs.
**Rationale:** Register ports create the state boundary between combinational evaluations.
**Formalization:** The layouts of the register, input, and result ports are part of the type. -/
structure SequentialCircuit (inputs registers outputs : List Ty) where
  initial : Env registers
  next : Ports (Circuit (registers ++ inputs)) registers
  observe : Ports (Circuit registers) outputs

/-- **Source:** Chapter 15, clocked datapath interpretation.
**Definition:** Execute one simultaneous register update in the source language.
**Rationale:** All right-hand sides read the old register values and the same input sample.
**Formalization:** Evaluate every driver in the appended register and input environment. -/
def RegisterProgram.step {inputs registers outputs : List Ty}
    (program : RegisterProgram inputs registers outputs)
    (old : Env registers) (input : Env inputs) : Env registers :=
  program.next.eval (fun _ expr => expr.eval (Env.append old input))

/-- **Source:** Chapter 15, clocked datapath interpretation.
**Definition:** Execute a clock edge in the word-level circuit.
**Rationale:** Each graph reads the old registers, and the resulting values form the next state.
**Formalization:** Evaluate the graphs in the same input snapshot. -/
def SequentialCircuit.step {inputs registers outputs : List Ty}
    (circuit : SequentialCircuit inputs registers outputs)
    (old : Env registers) (input : Env inputs) : Env registers :=
  circuit.next.eval (fun _ graph => graph.eval (Env.append old input))

/-- **Source:** Chapter 15, clocked datapath interpretation.
**Definition:** Read the source's output expressions from a given register state.
**Rationale:** Stored output and control status can be observed at every state.
**Formalization:** Evaluate the expressions in the register environment alone. -/
def RegisterProgram.read {inputs registers outputs : List Ty}
    (program : RegisterProgram inputs registers outputs) (state : Env registers) : Env outputs :=
  program.observe.eval (fun _ expr => expr.eval state)

/-- **Source:** Chapter 15, clocked datapath interpretation.
**Definition:** Read the lowered circuit's outputs from a register state.
**Rationale:** The output graphs are fed by the register ports.
**Formalization:** Evaluate the output graphs without advancing the clock. -/
def SequentialCircuit.read {inputs registers outputs : List Ty}
    (circuit : SequentialCircuit inputs registers outputs) (state : Env registers) : Env outputs :=
  circuit.observe.eval (fun _ graph => graph.eval state)

private def trace {State Input : Type} (initial : State) (step : State → Input → State)
    (stream : Nat → Input) : Nat → State
  | 0 => initial
  | t + 1 => step (trace initial step stream t) (stream t)

/-- **Source:** Chapter 15, clocked datapath interpretation.
**Definition:** The source registers after any number of clock edges.
**Rationale:** The initialized state can be stated separately from the first update.
**Formalization:** Edge number $t$ samples input $t$ to produce state $t+1$. -/
def RegisterProgram.stateAt {inputs registers outputs : List Ty}
    (program : RegisterProgram inputs registers outputs) (stream : Nat → Env inputs)
    (t : Nat) : Env registers :=
  trace (State := Env registers) (Input := Env inputs) program.initial program.step stream t

/-- **Source:** Chapter 15, clocked datapath interpretation.
**Definition:** The circuit registers after any number of clock edges.
**Rationale:** Every edge is available as a point at which to state an invariant.
**Formalization:** Edge number $t$ samples input $t$ to produce state $t+1$. -/
def SequentialCircuit.stateAt {inputs registers outputs : List Ty}
    (circuit : SequentialCircuit inputs registers outputs) (stream : Nat → Env inputs)
    (t : Nat) : Env registers :=
  trace (State := Env registers) (Input := Env inputs) circuit.initial circuit.step stream t

/-- **Source:** Chapter 15, clocked datapath interpretation.
**Statement:** A circuit's state at time zero is its initial state.
**Proof:** Unfold the zero-edge trace.
**Formalization:** This exposes initialization for applications of induction. -/
@[simp] theorem SequentialCircuit.stateAt_zero {inputs registers outputs : List Ty}
    (circuit : SequentialCircuit inputs registers outputs) (stream : Nat → Env inputs) :
    (circuit.stateAt stream 0 : Env registers) = (circuit.initial : Env registers) := rfl

/-- **Source:** Chapter 15, clocked datapath interpretation.
**Statement:** The circuit's state after edge $t$ results from one update.
**Proof:** Unfold the successor case of the trace.
**Formalization:** The old registers are exactly the state observed at time $t$. -/
@[simp] theorem SequentialCircuit.stateAt_succ {inputs registers outputs : List Ty}
    (circuit : SequentialCircuit inputs registers outputs) (stream : Nat → Env inputs) (t : Nat) :
    (circuit.stateAt stream (t + 1) : Env registers) =
      (circuit.step (circuit.stateAt stream t) (stream t) : Env registers) := rfl

/-- **Source:** Chapter 15, clocked datapath interpretation.
**Definition:** The source outputs at a given state of a run.
**Rationale:** An indexed observation can describe a partial result before the last edge.
**Formalization:** Evaluate the output expressions using the state reached at that index. -/
def RegisterProgram.resultAt {inputs registers outputs : List Ty}
    (program : RegisterProgram inputs registers outputs) (stream : Nat → Env inputs)
    (t : Nat) : Env outputs :=
  program.read (program.stateAt stream t)

/-- **Source:** Chapter 15, clocked datapath interpretation.
**Definition:** The circuit outputs at a given state of a run.
**Rationale:** A correctness theorem can describe intermediate and final results alike.
**Formalization:** Read the output graph values using the state reached at that index. -/
def SequentialCircuit.resultAt {inputs registers outputs : List Ty}
    (circuit : SequentialCircuit inputs registers outputs) (stream : Nat → Env inputs)
    (t : Nat) : Env outputs :=
  circuit.read (circuit.stateAt stream t)

/-!
## Checking the translation and proving invariants

`FormalArithmetic.Model.RegisterProgram.lower` compiles every next-state driver
and observation. Expression-level correctness gives equality for one update on
any old state. Induction on the number of edges gives
`FormalArithmetic.Model.RegisterProgram.stateAt_lower`. The output graphs read
the same states as the source expressions, so
`FormalArithmetic.Model.RegisterProgram.resultAt_lower` gives equality at
every observation.

To check an arithmetic feedback loop, choose a predicate of the clock index
and the stored words. For example, the index can count completed digits,
while decoded register values describe the current quotient and remainder.
Prove the predicate for the initial state and show how one datapath update
preserves it. The theorem `FormalArithmetic.Model.SequentialCircuit.invariant`
turns those two proofs into a statement about every state of the circuit on
the chosen input stream.
-/

/-- **Source:** Chapter 15, synchronous lowering used for the clocked datapath.
**Definition:** Lower the register and observation expressions to typed word-level graphs.
**Rationale:** The source specifies the same initial state and register layout as the circuit.
**Formalization:** Map expression lowering independently over the finite driver lists. -/
def RegisterProgram.lower {inputs registers outputs : List Ty}
    (program : RegisterProgram inputs registers outputs) :
    SequentialCircuit inputs registers outputs where
  initial := program.initial
  next := program.next.map fun _ expr => expr.lower
  observe := program.observe.map fun _ expr => expr.lower

/-- **Source:** Chapter 15, correctness of the clocked lowering.
**Statement:** Lowering preserves the next state for any old state and input sample.
**Proof:** Apply expression lowering correctness to every register driver.
**Formalization:** The equality covers the whole typed register environment. -/
theorem RegisterProgram.step_lower {inputs registers outputs : List Ty}
    (program : RegisterProgram inputs registers outputs)
    (old : Env registers) (input : Env inputs) :
    (program.lower.step old input : Env registers) = (program.step old input : Env registers) := by
  unfold SequentialCircuit.step RegisterProgram.step RegisterProgram.lower
  simp only [Ports.eval_map, Expr.lower_correct]

/-- **Source:** Chapter 15, correctness of the clocked lowering.
**Statement:** Lowering preserves the outputs read from any register state.
**Proof:** Apply expression lowering correctness to every output driver.
**Formalization:** The equality covers the whole typed output environment. -/
theorem RegisterProgram.read_lower {inputs registers outputs : List Ty}
    (program : RegisterProgram inputs registers outputs) (state : Env registers) :
    (program.lower.read state : Env outputs) = (program.read state : Env outputs) := by
  unfold SequentialCircuit.read RegisterProgram.read RegisterProgram.lower
  simp only [Ports.eval_map, Expr.lower_correct]

/-- **Source:** Chapter 15, correctness of the clocked lowering.
**Statement:** The source and lowered circuit have equal states at every edge.
**Proof:** Initialization is definitionally equal. At a successor edge apply the
one-step theorem after rewriting with the induction hypothesis.
**Formalization:** Both machines receive the same stream of typed inputs. -/
theorem RegisterProgram.stateAt_lower {inputs registers outputs : List Ty}
    (program : RegisterProgram inputs registers outputs) (stream : Nat → Env inputs) (t : Nat) :
    (program.lower.stateAt stream t : Env registers) = (program.stateAt stream t : Env registers) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (program.lower.step (program.lower.stateAt stream t) (stream t) : Env registers) =
      (program.step (program.stateAt stream t) (stream t) : Env registers)
    rw [ih, program.step_lower]

/-- **Source:** Chapter 15, correctness of the clocked lowering.
**Statement:** Every circuit observation equals the source observation at that edge.
**Proof:** The register states agree by induction, and output evaluation agrees on those states.
**Formalization:** The result includes the observation at the initialized state. -/
theorem RegisterProgram.resultAt_lower {inputs registers outputs : List Ty}
    (program : RegisterProgram inputs registers outputs) (stream : Nat → Env inputs) (t : Nat) :
    (program.lower.resultAt stream t : Env outputs) = (program.resultAt stream t : Env outputs) := by
  unfold SequentialCircuit.resultAt RegisterProgram.resultAt
  rw [program.stateAt_lower, program.read_lower]

/-- **Source:** Chapter 15, with the iteration invariants of Chapters 10 and 11 as applications.
**Statement:** An edge-indexed predicate holds throughout a circuit run if it holds initially
and each transition on the given input stream preserves it.
**Proof:** Induct on the number of completed edges.
**Formalization:** The predicate can refer to fixed parameters of the run through Lean closures. -/
theorem SequentialCircuit.invariant {inputs registers outputs : List Ty}
    (circuit : SequentialCircuit inputs registers outputs) (stream : Nat → Env inputs)
    (Inv : Nat → Env registers → Prop) (init : Inv 0 circuit.initial)
    (advance : ∀ t state, Inv t state → Inv (t + 1) (circuit.step state (stream t)))
    (t : Nat) : Inv t (circuit.stateAt stream t) := by
  induction t with
  | zero => exact init
  | succ t ih => exact advance t (circuit.stateAt stream t) ih

/-!
## A swap in one tick

Consider two two-bit registers initialized to $(1,2)$. Connect the output
of each to the other's next-state input. The snippet
`tick { next x = y; next y = x; }` lists the two destinations in register
order. In this two-register notation their names are also in scope on the
right-hand sides, where they mean reads of the old registers. The block
expands to the same typed driver list as the explicit constructors.

At state 0 the output pair is $(1,2)$. During the first cycle the two wires
carry 2 and 1. After the clock edge the registers contain $(2,1)$.
The second edge restores $(1,2)$. Both results follow for any width and
any initial words. The two register reads give the circuit a feedback path
and make the simultaneous commit visible.
-/

namespace ClockNotation

scoped syntax "tick" "{" "next" ident "=" term ";" "next" ident "=" term ";" "}" : term

macro_rules
  | `(tick { next $first:ident = $x:term; next $second:ident = $y:term; }) =>
    `((fun $first $second => Ports.cons $x (Ports.cons $y Ports.nil))
      (Expr.var Ref.here) (Expr.var (Ref.there Ref.here)))

end ClockNotation

open scoped ClockNotation in
/-- **Source:** Chapter 15, small simultaneous-write example.
**Definition:** Exchange two registers at every edge and expose the register values as outputs.
**Rationale:** Crossed connections suffice because both destinations update together.
**Formalization:** The clocked syntax expands to two typed expression drivers. -/
def swap (w : Nat) (x y : BitVec w) :
    RegisterProgram [] [.word w, .word w] [.word w, .word w] where
  initial := Env.push x (Env.push y Env.empty)
  «next» := tick { next x = y; next y = x; }
  observe := .cons (.var .here) (.cons (.var (.there .here)) .nil)

/-- **Source:** Chapter 15, small simultaneous-write example.
**Statement:** The two assignments in the swap elaborate to crossed reads.
**Proof:** Expand the clocked notation and the definition.
**Formalization:** Equality is stated on the typed syntax trees before lowering. -/
theorem swap_next (w : Nat) (x y : BitVec w) :
    (swap w x y).next = .cons (.var (.there .here)) (.cons (.var .here) .nil) := rfl

/-- **Source:** Chapter 15, small simultaneous-write example.
**Statement:** The first edge exchanges the two initial words.
**Proof:** Rewrite to the source block and evaluate each observation.
**Formalization:** The statement concerns the circuit outputs, for arbitrary width. -/
theorem swap_first (w : Nat) (x y : BitVec w) :
    ((swap w x y).lower.resultAt (fun _ => Env.empty) 1 : Env [.word w, .word w]) =
      (Env.push y (Env.push x Env.empty) : Env [.word w, .word w]) := by
  rw [RegisterProgram.resultAt_lower]
  rfl

/-- **Source:** Chapter 15, small simultaneous-write example.
**Statement:** The second edge restores the two initial words.
**Proof:** Rewrite to the source block and evaluate the two successive updates.
**Formalization:** The statement concerns the circuit outputs, for arbitrary width. -/
theorem swap_second (w : Nat) (x y : BitVec w) :
    ((swap w x y).lower.resultAt (fun _ => Env.empty) 2 : Env [.word w, .word w]) =
      (Env.push x (Env.push y Env.empty) : Env [.word w, .word w]) := by
  rw [RegisterProgram.resultAt_lower]
  rfl

/-!
## Composing clocked blocks

When one block feeds another, the downstream circuit samples what the
upstream circuit exposes before the edge. The upstream circuit also
updates its own state at that edge. In
`FormalArithmetic.Model.ClockedCascade`, each connection joins ports
with the same type. The entire circuit's state is the pair of component
states. For example, if both blocks store a sample in a register, the
sample consumed upstream at edge 0 appears in the downstream register
after edge 1. The theorem
`FormalArithmetic.Model.ClockedCascade.stateAt_components` makes the
timing precise by comparing each component to its own trace.
-/

/-- **Source:** Chapter 15, composition of registered datapaths.
**Definition:** Connect one circuit's observed ports to a second circuit's sampled input ports.
**Rationale:** The circuits run on the same clock and keep distinct register banks.
**Formalization:** Matching the intermediate layout makes every connection type-correct. -/
structure ClockedCascade (inputs wires outputs leftRegisters rightRegisters : List Ty) where
  upstream : SequentialCircuit inputs leftRegisters wires
  downstream : SequentialCircuit wires rightRegisters outputs

/-- **Source:** Chapter 15, composition of registered datapaths.
**Definition:** Advance both register banks on one edge.
**Rationale:** The downstream input is the observation of the old upstream state.
**Formalization:** The shared sample is computed from the first component of the old state. -/
def ClockedCascade.step {inputs wires outputs leftRegisters rightRegisters : List Ty}
    (circuit : ClockedCascade inputs wires outputs leftRegisters rightRegisters)
    (old : Env leftRegisters × Env rightRegisters) (input : Env inputs) :
    Env leftRegisters × Env rightRegisters :=
  (circuit.upstream.step old.1 input, circuit.downstream.step old.2 (circuit.upstream.read old.1))

/-- **Source:** Chapter 15, composition of registered datapaths.
**Definition:** The pair of register states of the connected circuit after any number of edges.
**Rationale:** A common trace index supplies the same clock to both stages.
**Formalization:** Start from the pair of initial environments and apply the paired step. -/
def ClockedCascade.stateAt {inputs wires outputs leftRegisters rightRegisters : List Ty}
    (circuit : ClockedCascade inputs wires outputs leftRegisters rightRegisters)
    (stream : Nat → Env inputs) (t : Nat) : Env leftRegisters × Env rightRegisters :=
  trace (Input := Env inputs) (circuit.upstream.initial, circuit.downstream.initial)
    circuit.step stream t

/-- **Source:** Chapter 15, composition of registered datapaths.
**Statement:** The paired trace follows the two component traces when the downstream samples
the upstream observations at each state.
**Proof:** Induct on the number of edges, using that both component updates read the old pair.
**Formalization:** The downstream stream uses `resultAt` of the upstream circuit. -/
theorem ClockedCascade.stateAt_components {inputs wires outputs leftRegisters rightRegisters : List Ty}
    (circuit : ClockedCascade inputs wires outputs leftRegisters rightRegisters)
    (stream : Nat → Env inputs) (t : Nat) :
    circuit.stateAt stream t =
      ((circuit.upstream.stateAt stream t : Env leftRegisters),
        (circuit.downstream.stateAt (circuit.upstream.resultAt stream) t : Env rightRegisters)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change circuit.step (circuit.stateAt stream t) (stream t) = _
    rw [ih]
    rfl

/-- **Source:** Chapter 15, composition of registered datapaths.
**Definition:** The outputs of the connected circuit at a given edge.
**Rationale:** The downstream output graph provides the observation of the whole cascade.
**Formalization:** Read the second component of the paired register state. -/
def ClockedCascade.resultAt {inputs wires outputs leftRegisters rightRegisters : List Ty}
    (circuit : ClockedCascade inputs wires outputs leftRegisters rightRegisters)
    (stream : Nat → Env inputs) (t : Nat) : Env outputs :=
  circuit.downstream.read (circuit.stateAt stream t).2

/-- **Source:** Chapter 15, composition of registered datapaths.
**Statement:** The cascade produces the downstream result on the upstream observation stream.
**Proof:** Substitute the component trace equality into the downstream observation.
**Formalization:** This exposes the timing contract without inspecting the next-state graphs. -/
theorem ClockedCascade.resultAt_components
    {inputs wires outputs leftRegisters rightRegisters : List Ty}
    (circuit : ClockedCascade inputs wires outputs leftRegisters rightRegisters)
    (stream : Nat → Env inputs) (t : Nat) :
    (circuit.resultAt stream t : Env outputs) =
      (circuit.downstream.resultAt (circuit.upstream.resultAt stream) t : Env outputs) := by
  unfold resultAt
  rw [stateAt_components]
  rfl

end FormalArithmetic.Model
