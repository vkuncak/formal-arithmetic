import FormalArithmetic.Add.Ripple

/-!
# Carry-save compression

A multiplier often needs the sum of several rows of bits. Computing an
ordinary sum after every row would repeatedly propagate carries across
the word. A 3:2 compressor instead takes three $w$-bit rows and leaves
two for the next stage. A full adder at each column $i$ records the
parity in one word and the carry in position $i$ of the other. Each
carry will therefore count for twice the weight of its column.

If the result is a pair $(s,c)$, its value is $s+2c$, interpreting both
words as natural numbers. Keeping $c$ unshifted preserves the carry from
the top column. To realize the factor of two with a shift, widen the carry
word before shifting.

## Why keep two words?

The compressor has no wire from one column to its neighbor. Each
column emits its parity bit and its own carry bit in parallel. During
the next stage, a carry from column 0 joins the wires of weight 2.
At the top boundary, the carry from column 1 represents weight 4.
Only one later carry-propagating addition is needed once a larger
collection of rows has been reduced to two words.

![Two-bit carry-save compressor. Two independent full adders take three input bits per column. Their sum weights are 1 and 2 and their carry weights are 2 and 4.](reader-figure:carry-save-2)

Each box implements the same arithmetic cell as the ripple adder,
with the third wire taking an input at that column's weight. In the
two-bit diagram, set all three input words to `11₂`. Each cell
receives three ones and emits a one on each output, so the two output
words are both `11₂`. Their value is $3+2\cdot 3=9$. The shift for
the next stage lines up the carry from the low cell with the sum
from the high cell.

Figure 8.4 and Lemma 8.7 in Russinoff describe this stage.
`compress3` and `compress3_correct` give the word-level
implementation and exact arithmetic guarantee. The reusable
invariant is preservation of the total as the number of rows
shrinks. In Chapter 9, `FormalArithmetic.Mul.reduceRows` groups
partial-product rows in threes, sends each group's two output rows
to the next round, and uses one carry-propagating addition when only
two rows remain.
-/

namespace FormalArithmetic.Add

/-- **Source:** Russinoff, Chapter 8, §8.1, Figure 8.4 and Lemma 8.7.
**Definition:** Compress three equal-width words to a sum word and an unshifted carry word.
**Rationale:** Each column emits parity and majority independently.
**Formalization:** Apply XOR for the sum and pairwise AND followed by OR for the carry. -/
def compress3 {w : Nat} (x y z : BitVec w) : BitVec w × BitVec w :=
  (x ^^^ y ^^^ z, (x &&& y) ||| (x &&& z) ||| (y &&& z))

/-!
## A four-bit example

Compressing `1101₂`, `1011₂`, and `0100₂` gives sum `0010₂` and carry
`1101₂`. The three input values add to $13+11+4=28$. The two output
values recover that total as $2+2\cdot13=28$.
Shifting the carry word as a four-bit word would produce `1010₂` and
lose the contribution of the top carry.

This command prints `(0x2#4, 0xd#4)`.

```lean
import FormalArithmetic.Add.CarrySave

#eval FormalArithmetic.Add.compress3 (0b1101 : BitVec 4) 0b1011 0b0100
```

## Why the two outputs have the same total

For width zero all words have value zero. For the induction step, add a
most significant column to each operand. The XOR, AND, and OR operations
act on that column independently of the lower word. Apply
`fullAdder_correct` to its three bits, multiply that equation by the
column weight, and add it to the identity for the lower words. This
gives `compress3_correct`, the weighted-sum identity at every width.

Figure 8.2 is the two-input version. `halfAdderWord` computes
propagate and generate for all columns in parallel. For instance,
`110₂` and `011₂` give propagate `101₂` and generate `010₂`,
representing $5+2\cdot2=9$. `halfAdderWord_correct` obtains the
identity by setting the third compressor input to zero. The same
pair of local signals will drive the carry blocks in lookahead.
-/

/-- **Source:** Russinoff, Chapter 8, §8.1, Lemma 8.7.
**Statement:** The unsigned inputs sum to the output sum word plus twice the carry word.
**Proof:** Induct on width, using the full-adder equation for each new high bit.
**Formalization:** Use `Nat` for the exact total and include width zero. -/
theorem compress3_correct {w : Nat} (x y z : BitVec w) :
    x.toNat + y.toNat + z.toNat =
      (compress3 x y z).1.toNat + 2 * (compress3 x y z).2.toNat := by
  induction w with
  | zero =>
    simp only [BitVec.toNat_zero_length, Nat.add_zero, Nat.mul_zero]
  | succ w ih =>
    have split (u : BitVec (w + 1)) :
        u = BitVec.cons (u.getLsbD w) (u.setWidth w) := by
      simpa only [BitVec.setWidth_eq] using BitVec.setWidth_succ (i := w) u
    have low := ih (x.setWidth w) (y.setWidth w) (z.setWidth w)
    have high := fullAdder_correct (x.getLsbD w) (y.getLsbD w) (z.getLsbD w)
    have weighted := congrArg (fun value : Nat => value * 2 ^ w) high
    rw [split x, split y, split z]
    simp only [fullAdder, Nat.add_mul, Nat.mul_assoc] at weighted
    simp only [compress3] at low
    simp only [compress3, BitVec.cons_or_cons, BitVec.cons_and_cons, BitVec.cons_xor_cons,
      BitVec.toNat_cons', Nat.shiftLeft_eq, Nat.mul_add]
    omega

/-- **Source:** Russinoff, Chapter 8, Figure 8.2.
**Definition:** Apply a half adder independently at each word position.
**Rationale:** Carry and sum bits remain in separate words until another stage uses them.
**Formalization:** The two result words are propagate and generate in that order. -/
def halfAdderWord {w : Nat} (x y : BitVec w) : BitVec w × BitVec w :=
  (x ^^^ y, x &&& y)

/-- **Source:** Russinoff, Chapter 8, Lemma 8.2 on unsigned words.
**Statement:** The weighted half-adder words equal the exact sum of the inputs.
**Proof:** Specialize the compressor theorem to a zero third word.
**Formalization:** The carry word retains its high bit, including when the exact sum exceeds the input width. -/
theorem halfAdderWord_correct {w : Nat} (x y : BitVec w) :
    x.toNat + y.toNat = (halfAdderWord x y).1.toNat + 2 * (halfAdderWord x y).2.toNat := by
  simpa [compress3, halfAdderWord] using compress3_correct x y (0 : BitVec w)

end FormalArithmetic.Add
