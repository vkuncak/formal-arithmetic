import Std

/-!
# Expressions and shared word wires

Consider adding `1111` and `0001` on a four-bit bus. The four output bits
are zero. To keep the carry in the result, the designer can widen both
unsigned operands to five bits *before* adding. Widening the zero result
afterward loses that information. In this embedded language the width is
part of the type of each expression, so the two choices build different
circuits. A word has one bit pattern. Each operation specifies whether to
read it as signed or unsigned.

A source expression also says which intermediate values can share hardware.
Suppose a local binding computes a sum used twice in the body. Lowering
the expression builds one addition node and connects its output to both
uses. Every node reads already available wires, giving an acyclic graph of
word operations. `FormalArithmetic.Model.Expr.lower_correct` says that
evaluating the graph gives the value of the source expression for every
input assignment. The same combinational logic can drive an output port or
a register's next value.

Russinoff explains how a C-like model with explicit word widths mediates
between a circuit description and a mathematical proof. The Lean language
here gives expressions, wires and clock edges their meanings directly.
For the hardware vocabulary, the register-transfer-level overview illustrates
where combinational logic sits between registers.
[Formal Verification of Arithmetic RTL](https://doi.org/10.4204/EPTCS.327.1) ·
[Open text](https://arxiv.org/abs/2009.13761) ·
[Register-transfer level](https://en.wikipedia.org/wiki/Register-transfer_level)
-/

namespace FormalArithmetic.Model

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** A circuit signal is a one-bit flag or a word of specified width.
**Rationale:** Circuit widths are part of their interfaces.
**Formalization:** A Boolean flag and a one-bit word are different types. -/
inductive Ty where
  | bit
  | word (width : Nat)
  deriving DecidableEq, Repr

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** Lean values on the wires.
**Rationale:** Each wire type has one native Lean interpretation.
**Formalization:** The abbreviation exposes Bool and BitVec instances during elaboration. -/
abbrev Ty.denote : Ty → Type
  | .bit => Bool
  | .word w => BitVec w

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** A typed wire reference. The newest available wire is at position zero.
**Rationale:** A reference witnesses that its signal is in scope.
**Formalization:** The two constructors implement a typed de Bruijn index. -/
inductive Ref : List Ty → Ty → Type where
  | here {g : List Ty} {t : Ty} : Ref (t :: g) t
  | there {g : List Ty} {a t : Ty} : Ref g t → Ref (a :: g) t

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** Values for all wires described by a context.
**Rationale:** The value returned by looking up a wire has the width of that wire.
**Formalization:** Use a dependent function from references to values. -/
abbrev Env (g : List Ty) : Type := ∀ {t}, Ref g t → t.denote

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** The unique environment with no wires.
**Rationale:** An empty context has no possible lookup.
**Formalization:** Eliminate the impossible reference. -/
def Env.empty : Env [] := fun {_} ref => nomatch ref

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** Give a value to the newest wire, retaining the earlier values.
**Rationale:** Existing wires remain available after binding a new value.
**Formalization:** The predecessor branch delegates to the old environment. -/
def Env.push {g : List Ty} {a : Ty} (value : a.denote) (tail : Env g) : Env (a :: g)
  | _, .here => value
  | _, .there ref => tail ref

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** Concatenate two port collections, retaining their original order.
**Rationale:** Next-state logic reads both the old registers and the current input ports.
**Formalization:** Append the second context after every wire of the first. -/
def Env.append {g d : List Ty} (left : Env g) (right : Env d) : Env (g ++ d) :=
  match g with
  | [] => right
  | _ :: _ => push (left .here) (append (fun {_} ref => left (.there ref)) right)

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** Unary word operations record their input and output widths.
**Rationale:** Bit extraction, signed shifts and width changes have explicit interfaces.
**Formalization:** The destination width of a resize may be smaller than its source width. -/
inductive Unary : Ty → Ty → Type where
  | not : Unary .bit .bit
  | wnot {w : Nat} : Unary (.word w) (.word w)
  | shl {w : Nat} (n : Nat) : Unary (.word w) (.word w)
  | lshr {w : Nat} (n : Nat) : Unary (.word w) (.word w)
  | ashr {w : Nat} (n : Nat) : Unary (.word w) (.word w)
  | bitAt {w : Nat} (i : Nat) : Unary (.word w) .bit
  | slice {w : Nat} (start len : Nat) : Unary (.word w) (.word len)
  | zeroExtend {w : Nat} (n : Nat) : Unary (.word w) (.word n)
  | signExtend {w : Nat} (n : Nat) : Unary (.word w) (.word n)

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** Interpret a unary gate. Width changes occur at explicit operators.
**Rationale:** Sign filling is an explicit choice of operator; out-of-range read bits are zero.
**Formalization:** Use bundled BitVec shifts, extraction and resize. -/
def Unary.eval {a t : Ty} : Unary a t → a.denote → t.denote
  | .not, x => !x
  | .wnot, x => ~~~x
  | .shl n, x => x <<< n
  | .lshr n, x => x >>> n
  | .ashr n, x => x.sshiftRight n
  | .bitAt i, x => x.getLsbD i
  | .slice start len, x => x.extractLsb' start len
  | .zeroExtend n, x => x.zeroExtend n
  | .signExtend n, x => x.signExtend n

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** Binary operations carry separate word and Boolean interfaces.
Fixed-width arithmetic retains the operand width.
**Rationale:** Signed and unsigned comparisons differ even for identical bit patterns.
**Formalization:** Addition, subtraction and multiplication are modular at the common word width. -/
inductive Binary : Ty → Ty → Ty → Type where
  | and : Binary .bit .bit .bit
  | or : Binary .bit .bit .bit
  | xor : Binary .bit .bit .bit
  | wand {w : Nat} : Binary (.word w) (.word w) (.word w)
  | wor {w : Nat} : Binary (.word w) (.word w) (.word w)
  | wxor {w : Nat} : Binary (.word w) (.word w) (.word w)
  | add {w : Nat} : Binary (.word w) (.word w) (.word w)
  | sub {w : Nat} : Binary (.word w) (.word w) (.word w)
  | mul {w : Nat} : Binary (.word w) (.word w) (.word w)
  | concat {w v : Nat} : Binary (.word w) (.word v) (.word (w + v))
  | eq {w : Nat} : Binary (.word w) (.word w) .bit
  | ult {w : Nat} : Binary (.word w) (.word w) .bit
  | slt {w : Nat} : Binary (.word w) (.word w) .bit

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** Interpret a binary gate using the bundled fixed-width arithmetic.
**Rationale:** The operators give precise behavior for every bit pattern.
**Formalization:** Signed comparison uses two’s-complement order; concatenation places the left word above the right. -/
def Binary.eval {a b t : Ty} : Binary a b t → a.denote → b.denote → t.denote
  | .and, x, y => x && y
  | .or, x, y => x || y
  | .xor, x, y => Bool.xor x y
  | .wand, x, y => x &&& y
  | .wor, x, y => x ||| y
  | .wxor, x, y => x ^^^ y
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .concat, x, y => x ++ y
  | .eq, x, y => x == y
  | .ult, x, y => x.ult y
  | .slt, x, y => x.slt y

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** Deeply embedded expressions over available typed wires. A local binding
makes one more wire available to the body.
**Rationale:** The syntax tree describes sharing with a scoped local binding.
**Formalization:** Well-formed operands and result widths are enforced by the constructors. -/
inductive Expr : List Ty → Ty → Type where
  | lit {g : List Ty} {t : Ty} : t.denote → Expr g t
  | var {g : List Ty} {t : Ty} : Ref g t → Expr g t
  | unary {g : List Ty} {a t : Ty} : Unary a t → Expr g a → Expr g t
  | binary {g : List Ty} {a b t : Ty} : Binary a b t → Expr g a → Expr g b → Expr g t
  | mux {g : List Ty} {t : Ty} : Expr g .bit → Expr g t → Expr g t → Expr g t
  | letE {g : List Ty} {a t : Ty} : Expr g a → Expr (a :: g) t → Expr g t

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** Evaluate the source tree with ordinary scoped binding semantics.
**Rationale:** Source expressions can be tested directly on typed inputs.
**Formalization:** A local binding evaluates its body in an extended environment. -/
def Expr.eval {g : List Ty} {t : Ty} (e : Expr g t) (env : Env g) : t.denote :=
  match e with
  | .lit value => value
  | .var ref => env ref
  | .unary op a => op.eval (a.eval env)
  | .binary op a b => op.eval (a.eval env) (b.eval env)
  | .mux c x y => if c.eval env then x.eval env else y.eval env
  | .letE value body => body.eval (Env.push (value.eval env) env)

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** One lowered operation. Its operands are references to existing wires.
**Rationale:** Referencing earlier wires ensures each graph node can be evaluated in order.
**Formalization:** Operands are typed references and therefore can be reused. -/
inductive Node (g : List Ty) : Ty → Type where
  | lit {t : Ty} : t.denote → Node g t
  | unary {a t : Ty} : Unary a t → Ref g a → Node g t
  | binary {a b t : Ty} : Binary a b t → Ref g a → Ref g b → Node g t
  | mux {t : Ty} : Ref g .bit → Ref g t → Ref g t → Node g t

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** Evaluate a single node by reading the wires it uses.
**Rationale:** Node evaluation is defined directly over wires.
**Formalization:** The operator semantics are shared with the source evaluator. -/
def Node.eval {g : List Ty} {t : Ty} (node : Node g t) (env : Env g) : t.denote :=
  match node with
  | .lit value => value
  | .unary op a => op.eval (env a)
  | .binary op a b => op.eval (env a) (env b)
  | .mux c x y => if env c then env x else env y

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** A topologically ordered word graph. A `bind` appends one wire to the
available context and `output` selects the final driver.
**Rationale:** Binding adds a node after its inputs; the final output selects an existing wire.
**Formalization:** The type of each continuation grows by one wire. -/
inductive Circuit : List Ty → Ty → Type where
  | output {g : List Ty} {t : Ty} : Ref g t → Circuit g t
  | bind {g : List Ty} {a t : Ty} : Node g a → Circuit (a :: g) t → Circuit g t

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** Evaluate in wire order. A stored wire can drive multiple later nodes.
**Rationale:** A graph can be executed directly with its input assignments.
**Formalization:** Compute each node, extend the environment, then evaluate the remaining graph. -/
def Circuit.eval {g : List Ty} {t : Ty} (c : Circuit g t) (env : Env g) : t.denote :=
  match c with
  | .output ref => env ref
  | .bind node next => next.eval (Env.push (node.eval env) env)

private def Ref.index {g : List Ty} {t : Ty} : Ref g t → Nat
  | .here => 0
  | .there previous => previous.index + 1

private def Ref.label {g : List Ty} {t : Ty} (nodes : Nat) (ref : Ref g t) : String :=
  if ref.index < nodes then s!"w{nodes - 1 - ref.index}" else s!"i{ref.index - nodes}"

private def Ty.valueLabel (t : Ty) (value : t.denote) : String :=
  match t with
  | .bit => toString value
  | .word w => s!"{value.toNat}#{w}"

private def Unary.label {a t : Ty} : Unary a t → String
  | .not => "not"
  | .wnot => "word-not"
  | .shl n => s!"shift-left {n}"
  | .lshr n => s!"shift-right {n}"
  | .ashr n => s!"signed-shift-right {n}"
  | .bitAt i => s!"bit {i}"
  | .slice start len => s!"slice {start} {len}"
  | .zeroExtend width => s!"zero-resize {width}"
  | .signExtend width => s!"signed-resize {width}"

private def Binary.label {a b t : Ty} : Binary a b t → String
  | .and => "and"
  | .or => "or"
  | .xor => "xor"
  | .wand => "word-and"
  | .wor => "word-or"
  | .wxor => "word-xor"
  | .add => "add"
  | .sub => "subtract"
  | .mul => "multiply"
  | .concat => "concatenate"
  | .eq => "equal"
  | .ult => "unsigned-less-than"
  | .slt => "signed-less-than"

private def Node.render {g : List Ty} {t : Ty} (node : Node g t) (nodes : Nat) : String :=
  match node with
  | .lit value => t.valueLabel value
  | .unary op a => s!"{op.label} ({a.label nodes})"
  | .binary op a b => s!"{op.label} ({a.label nodes}, {b.label nodes})"
  | .mux c a b => s!"mux ({c.label nodes}, {a.label nodes}, {b.label nodes})"

private def Circuit.lines {g : List Ty} {t : Ty} (c : Circuit g t) (nodes : Nat) :
    List String :=
  match c with
  | .output ref => [s!"out = {ref.label nodes}"]
  | .bind node next => s!"w{nodes} = {node.render nodes}" :: next.lines (nodes + 1)

/-- **Source:** Word-graph presentation for the Lean model inspired by Russinoff, Chapter 15.
**Definition:** Display the numbered wires and their drivers, ending with the output.
**Rationale:** Repeated wire names make shared computation visible.
**Formalization:** Input labels follow context order and internal labels follow evaluation order. -/
def Circuit.render {g : List Ty} {t : Ty} (c : Circuit g t) : String :=
  String.intercalate "\n" (c.lines 0)

private abbrev Renaming (g d : List Ty) : Type := ∀ {t}, Ref g t → Ref d t

private def Renaming.id {g : List Ty} : Renaming g g := fun {_} ref => ref

private def Renaming.comp {g d h : List Ty} (ρ : Renaming g d) (σ : Renaming d h) :
    Renaming g h := fun {_} ref => σ (ρ ref)

private def Renaming.push {g d : List Ty} {a : Ty} (wire : Ref d a) (ρ : Renaming g d) :
    Renaming (a :: g) d
  | _, .here => wire
  | _, .there ref => ρ ref

private def Env.rename {g d : List Ty} (env : Env d) (ρ : Renaming g d) : Env g :=
  fun {_} ref => env (ρ ref)

private def Circuit.connect {g : List Ty} {a t : Ty} (c : Circuit g a)
    (k : ∀ {d : List Ty}, Renaming g d → Ref d a → Circuit d t) : Circuit g t :=
  match c with
  | .output ref => k Renaming.id ref
  | .bind node next => .bind node
      (next.connect (fun ρ ref => k (Renaming.comp (Ref.there) ρ) ref))

private theorem Circuit.connect_eval {g : List Ty} {a t : Ty} (c : Circuit g a)
    (k : ∀ {d : List Ty}, Renaming g d → Ref d a → Circuit d t)
    (post : Env g → a.denote → t.denote)
    (hk : ∀ {d : List Ty} (ρ : Renaming g d) (env : Env d) (ref : Ref d a),
      (k ρ ref).eval env = post (env.rename ρ) (env ref))
    (env : Env g) : (c.connect k).eval env = post env (c.eval env) := by
  induction c with
  | output ref =>
      exact hk Renaming.id env ref
  | bind node next ih =>
      exact ih
        (fun ρ ref => k (Renaming.comp (Ref.there) ρ) ref)
        (fun e value => post (e.rename (Ref.there)) value)
        (fun ρ e ref => hk (Renaming.comp (Ref.there) ρ) e ref)
        (Env.push (node.eval env) env)

private def Expr.lowerWith {g d : List Ty} {t : Ty} (e : Expr g t) (ρ : Renaming g d) :
    Circuit d t :=
  match e with
  | .lit value => .bind (.lit value) (.output .here)
  | .var ref => .output (ρ ref)
  | .unary op a => (a.lowerWith ρ).connect fun _ ar =>
      .bind (.unary op ar) (.output .here)
  | .binary op a b => (a.lowerWith ρ).connect fun σ ar =>
      (b.lowerWith (Renaming.comp ρ σ)).connect fun η br =>
        .bind (.binary op (η ar) br) (.output .here)
  | .mux c x y => (c.lowerWith ρ).connect fun σ cr =>
      (x.lowerWith (Renaming.comp ρ σ)).connect fun η xr =>
        (y.lowerWith (Renaming.comp (Renaming.comp ρ σ) η)).connect fun θ yr =>
          .bind (.mux (θ (η cr)) (θ xr) yr) (.output .here)
  | .letE value body => (value.lowerWith ρ).connect fun σ ar =>
      body.lowerWith (Renaming.push ar (Renaming.comp ρ σ))

private theorem Expr.lowerWith_eval {g d : List Ty} {t : Ty} (e : Expr g t)
    (ρ : Renaming g d) (env : Env d) : (e.lowerWith ρ).eval env = e.eval (env.rename ρ) := by
  induction e generalizing d with
  | lit value => rfl
  | var ref => rfl
  | unary op a ih =>
      rw [Expr.lowerWith, Circuit.connect_eval _ _
        (fun _ value => op.eval value) (by intros; rfl), ih, Expr.eval]
  | binary op a b iha ihb =>
      rw [Expr.lowerWith, Circuit.connect_eval _ _
        (fun env value => op.eval value (b.eval (env.rename ρ))) ?_, iha, Expr.eval]
      intro d' σ env' ar
      rw [Circuit.connect_eval _ _ (fun e value => op.eval (e ar) value) (by intros; rfl), ihb]
      rfl
  | mux c x y ihc ihx ihy =>
      rw [Expr.lowerWith, Circuit.connect_eval _ _
        (fun env value => if value then x.eval (env.rename ρ) else y.eval (env.rename ρ)) ?_,
        ihc, Expr.eval]
      intro d' σ env' cr
      rw [Circuit.connect_eval _ _
        (fun env value => if env cr then value else y.eval (env.rename (Renaming.comp ρ σ))) ?_, ihx]
      · rfl
      intro d'' η env'' xr
      rw [Circuit.connect_eval _ _ (fun e value => if e (η cr) then e xr else value) (by intros; rfl), ihy]
      rfl
  | letE value body ihv ihb =>
      rw [Expr.lowerWith, Circuit.connect_eval _ _
        (fun env value => body.eval (Env.push value (env.rename ρ))) ?_, ihv, Expr.eval]
      intro d' σ env' ar
      rw [ihb]
      congr 1
      funext t ref
      cases ref <;> rfl

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Definition:** Lower expressions into word-level operations with shared local wires.
**Rationale:** The ordered graph represents combinational logic independently of the expression tree.
**Formalization:** A continuation threads the current wire names through lowering; local variables point to the driver once. -/
def Expr.lower {g : List Ty} {t : Ty} (e : Expr g t) : Circuit g t :=
  e.lowerWith Renaming.id

/-- **Source:** Lean model inspired by Russinoff, Chapter 15.
**Statement:** The lowered word graph and the source expression agree for every
assignment of their typed inputs.
**Proof:** Induct on the expression and compose wire renamings at each graph connection.
**Formalization:** The proof holds for every width and input assignment. -/
theorem Expr.lower_correct {g : List Ty} {t : Ty} (e : Expr g t) (env : Env g) :
    e.lower.eval env = e.eval env :=
  e.lowerWith_eval Renaming.id env

/-- Within the `FormalArithmetic.Model` scope, an infix word sum builds
an explicit wrapping addition in the syntax tree. -/
scoped infixl:65 " +ᵉ " => Expr.binary Binary.add

/-- Within the `FormalArithmetic.Model` scope, an infix word difference
builds an explicit wrapping subtraction in the syntax tree. -/
scoped infixl:65 " -ᵉ " => Expr.binary Binary.sub

end FormalArithmetic.Model
