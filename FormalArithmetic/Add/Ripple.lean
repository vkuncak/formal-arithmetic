import Init.Data.BitVec.Lemmas
import Init.Omega

/-!
# Ripple-carry addition

Consider adding one to a word ending in a run of ones. Every bit in
the run turns to zero, and the carry reaches the first zero above the
run. If the whole word consists of ones, the carry leaves the word
altogether. A ripple adder makes that dependency visible one column
at a time. For two unsigned $w$-bit inputs and an incoming carry it
returns $w$ low bits and a last carry of weight $2^w$. Numbering
columns from 0 gives each set bit $i$ its usual weight $2^i$.

## Which part of the sum matters?

A datapath that stores only $w$ bits uses the low word, the exact
sum modulo $2^w$. To add two multiword integers, feed the carry from
the low-word addition into the next word. For example, with two-bit
words, a low-word total of 5 contributes the stored value 1 to the
low word and 1 to the next word, where it has weight 4. The same
interface serves both uses. `addCarry` computes the pair, and
`addCarry_correct` proves its exact weighted value. The agreement
also provides a reference for the carry-lookahead and prefix adders.
-/

namespace FormalArithmetic.Add

/-!
## Half adders

With two input bits and no incoming carry, XOR directly supplies the
low bit, and AND supplies the bit of weight two. This two-gate circuit
is a half adder. The full adder uses two half adders. The first adds $x$ and $y$. The second adds their low
bit to the carry-in. An OR combines their carry outputs.

![One-bit half adder. Both inputs feed an XOR for the sum and an AND for the carry.](reader-figure:half-adder)

The two-gate `FormalArithmetic.Add.halfAdder` implements Russinoff's
Figure 8.1. With both inputs high, it emits zero on the sum wire
and one on the carry wire. The wires have weights 1 and 2, so
`halfAdder_correct` accounts for the total of 2. With a third
one from the preceding column, `FormalArithmetic.Add.fullAdder`
emits one on both wires for a total of 3. That extra input makes
the cell in Figure 8.3 usable in the middle of an addition.
-/

/-- **Source:** Russinoff, Chapter 8, §8.1, Figure 8.1.
**Definition:** Compute the low bit and carry of the sum of two bits.
**Rationale:** XOR gives the sum bit and AND detects the total of two.
**Formalization:** Return the low bit first and then the carry of weight two. -/
def halfAdder (x y : Bool) : Bool × Bool := (xor x y, x && y)

/-- **Source:** Russinoff, Chapter 8, Lemma 8.1.
**Statement:** The weighted half-adder outputs equal the exact total of the inputs.
**Proof:** Check the four Boolean input pairs.
**Formalization:** Interpret bits as natural numbers. -/
theorem halfAdder_correct (x y : Bool) :
    x.toNat + y.toNat = (halfAdder x y).1.toNat + 2 * (halfAdder x y).2.toNat := by
  cases x <;> cases y <;> rfl

/-!
## One column

A wire carries either 0 or 1. AND is 1 when both inputs are 1.
OR is 1 when either input is 1. XOR is 1 when the inputs differ.
Two XOR gates give the low bit of the sum of three wires. The
first XOR also feeds the carry logic. When both data inputs
are 1, their AND sets the carry. When exactly one is 1, the
first XOR is 1 and the outgoing carry is the incoming carry.

![Gate schematic for a full adder. Two XOR gates compute the sum. The AND of the inputs and the AND of their XOR with the incoming carry feed the carry OR.](reader-figure:full-adder)

A full adder reads the two input bits in one column and the carry from the
previous column of lower weight. Its sum bit is the parity of the three
inputs. Its outgoing carry is set when at least two inputs are set. If
$[b]$ denotes the number 0 or 1 represented by a bit, the outputs obey
$[x]+[y]+[c_{\mathrm{in}}]=[s]+2[c_{\mathrm{out}}]$.
The declaration `fullAdder_correct` proves this identity for every input.

The carry identity immediately before Lemma 8.6 and Figure 8.3 give the
majority expression with the three pairs $xy$, $xc_{\mathrm{in}}$, and
$yc_{\mathrm{in}}$. The last term printed in Lemma 8.6 repeats the second
input. Taking $(x,y,c_{\mathrm{in}})=(0,1,0)$ exposes the difference
because the only set bit should appear in the sum.
-/

/-- **Source:** Russinoff, Chapter 8, §8.1, Figure 8.3 and Lemma 8.6.
**Definition:** Compute the sum and outgoing carry of three bits.
**Rationale:** An odd total sets the sum bit. A total of two or three sets the carry.
**Formalization:** Return parity and Boolean majority, in that order. -/
def fullAdder (x y cin : Bool) : Bool × Bool :=
  (xor (xor x y) cin, (x && y) || (x && cin) || (y && cin))

/-- **Source:** Russinoff, Chapter 8, Lemma 8.6, with the carry expression from Figure 8.3.
**Statement:** The sum of the three inputs equals the output bit plus twice the carry.
**Proof:** Evaluate the eight Boolean triples.
**Formalization:** Use `Bool.toNat` for the value of each bit. -/
theorem fullAdder_correct (x y cin : Bool) :
    x.toNat + y.toNat + cin.toNat =
      (fullAdder x y cin).1.toNat + 2 * (fullAdder x y cin).2.toNat := by
  cases x <;> cases y <;> cases cin <;> decide

/-!
## From columns to words

Start at the least significant bit with the given carry. Each column produces
one bit of the answer and passes a carry to the next column. The empty
prefix has sum zero and passes through the original carry.

For example, adding `1011₂` and `0100₂` with carry-in 1 gives `0000₂` and
carry-out 1. After the first two columns the carry is still 1. The third
column sees $0+1+1=2$, and the fourth sees $1+0+1=2$. Each column emits
0 and passes 1 onward. The final carry accounts for the whole value 16.

In a Lean file that imports this module, the following command prints
`(0x0#4, true)`, where `#4` indicates the width of the sum word.

```lean
import FormalArithmetic.Add.Ripple

#eval FormalArithmetic.Add.addCarry (0b1011 : BitVec 4) 0b0100 true
```
-/

/-!
## Two columns and a carry across the boundary

Each box marked FA is a copy of the one-column full adder. The
orange wire is the carry chain. For $x=11_2$, $y=01_2$, and carry-in
zero, column 0 receives two ones. It emits sum bit zero and carry one.
Column 1 receives $1+0+1$, so it also emits zero and carry one.
The result is the two-bit word $00_2$ with carry one, representing $4$.

![Two-bit ripple adder. The first full adder uses the low input bits and feeds its carry into the second full adder. Each box also emits its own sum bit.](reader-figure:ripple-2)

Trace the orange wire in the diagram to see the cost of this circuit.
The cells in Russinoff's Figure 8.5 have the same local connections,
so a longer word extends the same layout. A run of columns with exactly
one input bit set passes the carry through every cell in order, giving
a carry path that can grow linearly with width. `FormalArithmetic.Add.Circuit.ripple`
builds that chain explicitly. `ripple_eval` links its evaluation to
`addCarry`, whose invariant below explains why every bit has the
correct weight.
-/

private def addPrefix {w : Nat} (x y : BitVec w) (cin : Bool) :
    (n : Nat) → BitVec n × Bool
  | 0 => (0, cin)
  | n + 1 =>
    let (sum, carry) := addPrefix x y cin n
    let (bit, nextCarry) := fullAdder (x.getLsbD n) (y.getLsbD n) carry
    (BitVec.cons bit sum, nextCarry)

/-- **Source:** Russinoff, Chapter 8, §8.1, Figure 8.5 and Lemma 8.9.
**Definition:** Add words of the same width with a carry-in. Return the sum word and the final
carry. At width zero the sum word is empty and the final carry equals the incoming one.
**Rationale:** The outgoing carry records whether the exact result reaches the next bit position.
**Formalization:** Recur on the number of processed columns. Read bits from the original words
and prepend each new sum bit above the low bits already computed. -/
def addCarry {w : Nat} (x y : BitVec w) (cin : Bool) : BitVec w × Bool :=
  addPrefix x y cin w

/-!
## The carry invariant

After processing $n$ columns, the low $n$ bits of the two operands plus the
original carry equal the partial sum word plus $2^n$ times the current carry.
Processing column $n$ adds the two operand bits at weight $2^n$. At the same
weight the one-column identity replaces those bits and the current carry by
the new sum bit and a carry of weight $2^{n+1}$.

<details class="proof" markdown="1">
<summary>Why this proves the full result</summary>

For $n=0$, the word contributions are zero and the carry has weight one,
so the equation holds. For the induction step, applying the identity to
one more column preserves it. Taking $n=w$ uses every input bit and gives
`addCarry_correct`. An unsigned $w$-bit sum word has value below $2^w$, so
the theorem uniquely determines the word and carry even when the sum wraps.

</details>
-/

private theorem addPrefix_correct {w : Nat} (x y : BitVec w) (cin : Bool) (n : Nat) :
    (x.setWidth n).toNat + (y.setWidth n).toNat + cin.toNat =
      (addPrefix x y cin n).1.toNat + 2 ^ n * (addPrefix x y cin n).2.toNat := by
  induction n with
  | zero => simp [addPrefix, BitVec.toNat_zero_length]
  | succ n ih =>
    have hx := congrArg BitVec.toNat (BitVec.setWidth_succ (i := n) x)
    have hy := congrArg BitVec.toNat (BitVec.setWidth_succ (i := n) y)
    have column :=
      fullAdder_correct (x.getLsbD n) (y.getLsbD n) (addPrefix x y cin n).2
    have weighted := congrArg (fun value : Nat => 2 ^ n * value) column
    simp only [Nat.mul_add, ← Nat.mul_assoc] at weighted
    simp only [BitVec.toNat_cons', Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ n)] at hx hy
    simp only [addPrefix, BitVec.toNat_cons', Nat.shiftLeft_eq, Nat.pow_succ,
      Nat.mul_comm _ (2 ^ n)]
    omega

/-- **Source:** Russinoff, Chapter 8, §8.1, Lemma 8.9.
**Statement:** The returned word and carry give the exact unsigned sum, treating the final carry
as a bit at position `w`.
**Proof:** Apply the prefix invariant at the full width.
**Formalization:** The equation is over `Nat` and covers every width and both carry-in values. -/
theorem addCarry_correct {w : Nat} (x y : BitVec w) (cin : Bool) :
    x.toNat + y.toNat + cin.toNat =
      (addCarry x y cin).1.toNat + 2 ^ w * (addCarry x y cin).2.toNat := by
  simpa only [addCarry, BitVec.setWidth_eq] using addPrefix_correct x y cin w

end FormalArithmetic.Add
