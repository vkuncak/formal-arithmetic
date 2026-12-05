import FormalArithmetic.Add.Ripple

/-!
# Carry lookahead

Imagine asking a block of columns what it would do with each possible
carry-in. Two answers suffice for the whole block, so several blocks
can do their work before the actual carry arrives. For one column,
the generate bit $g$ is set when both input bits are one and the
propagate bit $p$ when exactly one is one. For incoming carry $c$,
the outgoing carry is $g\lor(p\land c)$. A column can generate a
carry, pass one on, or clear it.

The same rule describes an entire contiguous block. To combine two
blocks, feed the carry from the less significant block into the more
significant block. The resulting pair describes their union. If the
upper block is $(g_H,p_H)$ and the lower one is $(g_L,p_L)$, the join
has generate $g_H\lor(p_H\land g_L)$ and propagate $p_H\land p_L$.
A block generates on its own or passes a carry generated below it.

## Look ahead over two columns

A pair at column 0 already describes its whole prefix. The pair at
column 1 combines the high and low column pairs. Apply the original
carry-in to both prefixes to get the carries after columns 0 and 1.
The low sum bit is $p_0$ XOR the carry-in. The high sum bit is $p_1$
XOR the carry after column 0. This turns carry calculation into a
problem of joining blocks in advance.

![Two-column prefix diagram. The low pair passes through while the high pair joins it to produce the two-column carry pair.](reader-figure:lookahead-2)

For a worked expansion of the carry equations, see Wikipedia’s
[carry-lookahead adder](https://en.wikipedia.org/wiki/Carry-lookahead_adder).
-/

namespace FormalArithmetic.Add

/-- **Source:** Russinoff, Chapter 8, Definition 8.2.
**Definition:** A generate bit followed by a propagate bit.
**Rationale:** Two bits describe the carry function of a block.
**Formalization:** Use a pair of Booleans. -/
abbrev CarryPair := Bool × Bool

/-- **Source:** Russinoff, Chapter 8, Definition 8.1.
**Definition:** The pair for a block of width zero.
**Rationale:** An empty block passes its incoming carry through.
**Formalization:** Generation is false and propagation is true. -/
def carryIdentity : CarryPair := (false, true)

/-- **Source:** Russinoff, Chapter 8, Lemmas 8.10 and 8.14.
**Definition:** Evaluate the carry out for the given carry in.
**Rationale:** A block generates its own carry or propagates the incoming one.
**Formalization:** Compute $g\lor(p\land c)$. -/
def carryApply (block : CarryPair) (cin : Bool) : Bool :=
  block.1 || (block.2 && cin)

/-- **Source:** Russinoff, Chapter 8, Definition 8.3.
**Definition:** Join adjacent high and low carry blocks.
**Rationale:** Apply the lower block first, then the upper block.
**Formalization:** Generation comes from the upper block or from a lower block that it propagates.
Propagation requires both blocks to propagate. -/
def carryCompose (upper lower : CarryPair) : CarryPair :=
  (upper.1 || (upper.2 && lower.1), upper.2 && lower.2)

/-- **Source:** Russinoff, Chapter 8, Lemma 8.12.
**Statement:** Grouping adjacent combinations in either order gives the same pair.
**Proof:** Distribute Boolean conjunction over disjunction.
**Formalization:** Rewrite the expanded Boolean expressions. -/
theorem carryCompose_assoc (a b c : CarryPair) :
    carryCompose (carryCompose a b) c = carryCompose a (carryCompose b c) := by
  simp [carryCompose, Bool.and_or_distrib_left, Bool.and_assoc, Bool.or_assoc]

private theorem carryCompose_id_left (a : CarryPair) : carryCompose carryIdentity a = a := by
  simp [carryCompose, carryIdentity]

private theorem carryCompose_id_right (a : CarryPair) : carryCompose a carryIdentity = a := by
  simp [carryCompose, carryIdentity]

/-- **Source:** Russinoff, Chapter 8, Definition 8.3 and Lemma 8.14.
**Statement:** The joined block acts as the composition of the two carry functions.
**Proof:** Expand the Boolean formulas.
**Formalization:** The lower block receives the original carry. -/
theorem carryApply_compose (upper lower : CarryPair) (cin : Bool) :
    carryApply (carryCompose upper lower) cin =
      carryApply upper (carryApply lower cin) := by
  simp [carryCompose, carryApply, Bool.and_or_distrib_left, Bool.and_assoc, Bool.or_assoc]

/-- **Source:** Russinoff, Chapter 8, Definitions 8.1–8.2 and Lemma 8.10.
**Definition:** Generate and propagate for one pair of operand bits.
**Rationale:** Two set bits generate a carry. Exactly one set bit propagates it.
**Formalization:** Compute AND and XOR. -/
def carryBit (x y : Bool) : CarryPair := (x && y, xor x y)

private theorem carryBit_apply (x y cin : Bool) :
    carryApply (carryBit x y) cin = (fullAdder x y cin).2 := by
  cases x <;> cases y <;> cases cin <;> rfl

/-!
## Contiguous blocks

We identify a block by its least significant column and its length.
It contains the half-open interval $[\ell,\ell+n)$. This convention makes
the split at $\ell+m$ describe two adjacent blocks of lengths $m$ and
$n$ with no overlap. The two blocks can be joined to recover the pair
for length $m+n$, as expressed by `carryBlock_append`.

The pair $G,P$ is a description of a function on one input bit.
For a single column, inputs `00` clear the carry, `01` and `10`
pass it through, and `11` set it. In a two-column block with `11`
below `01`, the low column sets the carry and the high column
passes it through. A nonpropagating column can change this behavior.
With `00` above the generating column the carry is cleared. With
`00` below it the carry is set. Thus the order of adjacent blocks
matters.
`carryApply_compose` makes that order explicit, and
`carryCompose_assoc` (Lemma 8.12) lets a circuit regroup the same
ordered blocks into a tree.
-/

/-- **Source:** Russinoff, Chapter 8, Definitions 8.1–8.3 and Lemma 8.13.
**Definition:** The generate/propagate pair for the columns from `lo` up to `lo + len`, exclusive.
**Rationale:** Adjoining a high column composes its carry action with the action of the prefix.
**Formalization:** Recur on the length with an empty block as the base. -/
def carryBlock (bits : Nat → CarryPair) (lo : Nat) : Nat → CarryPair
  | 0 => carryIdentity
  | n + 1 => carryCompose (bits (lo + n)) (carryBlock bits lo n)

/-- **Source:** Russinoff, Chapter 8, Lemma 8.10.
**Statement:** A block of one column is its column pair.
**Proof:** The empty prefix acts as the identity.
**Formalization:** Reduce the recurrence at length one. -/
theorem carryBlock_singleton (bits : Nat → CarryPair) (lo : Nat) :
    carryBlock bits lo 1 = bits lo := by
  simp [carryBlock, carryCompose_id_right]

/-- **Source:** Russinoff, Chapter 8, Lemma 8.13.
**Statement:** Joining two consecutive blocks produces the pair for their union.
**Proof:** Induct on the length of the upper block, using associativity to move the last column.
**Formalization:** The upper block begins at `lo + m`. Empty blocks are permitted. -/
theorem carryBlock_append (bits : Nat → CarryPair) (lo m n : Nat) :
    carryCompose (carryBlock bits (lo + m) n) (carryBlock bits lo m) =
      carryBlock bits lo (m + n) := by
  induction n with
  | zero => simp [carryBlock, carryCompose_id_left]
  | succ n ih =>
    simp only [carryBlock, carryCompose_assoc, ih, Nat.add_assoc]
    rfl

/-!
## Expanded lookahead

Each generation term tests whether one column generates a carry and
every higher column propagates it. OR these terms to obtain generation
for the whole block. The block propagates when every one of its columns
does. The incoming carry is applied only after these terms have been
computed.

For three columns numbered from the low end, the carry out is
$g_2 \lor p_2g_1 \lor p_2p_1g_0 \lor p_2p_1p_0c_{\mathrm{in}}$.
Each product can be evaluated using the operand bits and carry-in
directly. No term reads the computed carry-out of a lower prefix.

Russinoff develops this expansion from Eq. (8.1) in §8.1.
`carryLookahead` computes its block pair and `carryLookahead_eq`
relates it to the ordered block specification. For a wide adder,
forming a separate expansion for every prefix repeats many
conjunctions. The networks in §8.2 arrange shared intermediate
pairs so they can supply several outputs. Both approaches use
`addFromPrefixes` to apply the original carry-in and compute the
sum, and `addLookahead_correct` gives the same weighted contract
as `addCarry_correct` without requiring a power-of-two width.
-/

private def lookPropagate (bits : Nat → CarryPair) : Nat → Nat → Bool
  | _, 0 => true
  | lo, n + 1 => (bits lo).2 && lookPropagate bits (lo + 1) n

private def lookGenerate (bits : Nat → CarryPair) : Nat → Nat → Bool
  | _, 0 => false
  | lo, n + 1 =>
    lookGenerate bits (lo + 1) n || (lookPropagate bits (lo + 1) n && (bits lo).1)

/-- **Source:** Russinoff, Chapter 8, §8.1, carry lookahead following Eq. (8.1).
**Definition:** Form the expanded generate and propagate expressions for a block.
**Rationale:** Each product term accounts for a carry generated in one column and passed by
every more significant column.
**Formalization:** Use a disjunction over generation terms and a conjunction for propagation. -/
def carryLookahead (bits : Nat → CarryPair) (lo len : Nat) : CarryPair :=
  (lookGenerate bits lo len, lookPropagate bits lo len)

/-- **Source:** Russinoff, Chapter 8, §8.1 and Lemma 8.13.
**Statement:** The expanded expressions equal the contiguous-block pair.
**Proof:** Split off the lowest column and apply the induction hypothesis to the upper block.
**Formalization:** Use the block-joining lemma and commutativity of Boolean AND. -/
theorem carryLookahead_eq (bits : Nat → CarryPair) (lo len : Nat) :
    carryLookahead bits lo len = carryBlock bits lo len := by
  induction len generalizing lo with
  | zero => rfl
  | succ n ih =>
    have unfoldStep : carryLookahead bits lo (n + 1) =
        carryCompose (carryLookahead bits (lo + 1) n) (bits lo) := by
      simp [carryLookahead, lookGenerate, lookPropagate, carryCompose, Bool.and_comm]
    rw [unfoldStep, ih, ← carryBlock_singleton bits lo, carryBlock_append, Nat.add_comm 1 n]

/-- **Source:** Russinoff, Chapter 8, Definition 8.2 and Lemma 8.10.
**Definition:** A column pair read from two words.
**Rationale:** Each column depends only on the corresponding bits of the input words.
**Formalization:** Use `getLsbD` to number columns from zero at the least significant end. -/
def wordCarryPairs {w : Nat} (x y : BitVec w) (i : Nat) : CarryPair :=
  carryBit (x.getLsbD i) (y.getLsbD i)

private def sumFromCarries {w : Nat} (x y : BitVec w) (cin : Bool)
    (prefixes : Nat → CarryPair) : (n : Nat) → BitVec n
  | 0 => 0
  | n + 1 =>
    BitVec.cons (fullAdder (x.getLsbD n) (y.getLsbD n) (carryApply (prefixes n) cin)).1
      (sumFromCarries x y cin prefixes n)

/-- **Source:** Russinoff, Chapter 8, §8.2, parallel prefix adder steps 3–4.
**Definition:** Assemble a sum word and final carry from the supplied prefix pairs.
**Rationale:** Each sum bit uses its own prefix carry, and the final carry uses the full prefix.
**Formalization:** Index the supplied pairs by the number of preceding columns. -/
def addFromPrefixes {w : Nat} (x y : BitVec w) (cin : Bool) (prefixes : Nat → CarryPair) :
    BitVec w × Bool :=
  (sumFromCarries x y cin prefixes w, carryApply (prefixes w) cin)

private theorem sumFromCarries_getLsbD {w : Nat} (x y : BitVec w) (cin : Bool)
    (prefixes : Nat → CarryPair) (n i : Nat) (hi : i < n) :
    (sumFromCarries x y cin prefixes n).getLsbD i =
      (fullAdder (x.getLsbD i) (y.getLsbD i) (carryApply (prefixes i) cin)).1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumFromCarries, BitVec.getLsbD_cons]
    by_cases last : i = n
    · subst i
      rw [ite_eq_left rfl]
    · rw [ite_eq_right last, ih (by omega)]

/-- **Source:** Russinoff, Chapter 8, §8.2, parallel prefix adder step 4.
**Statement:** A sum bit reads the carry computed from its own low prefix.
**Proof:** Pass over subsequent high columns until the requested bit is the highest one.
**Formalization:** State the result for in-range indices with `getLsbD`. -/
theorem addFromPrefixes_sumBit {w : Nat} (x y : BitVec w) (cin : Bool)
    (prefixes : Nat → CarryPair) (i : Nat) (hi : i < w) :
    (addFromPrefixes x y cin prefixes).1.getLsbD i =
      (fullAdder (x.getLsbD i) (y.getLsbD i) (carryApply (prefixes i) cin)).1 :=
  sumFromCarries_getLsbD x y cin prefixes w i hi

private theorem sumFromCarries_correct {w : Nat} (x y : BitVec w) (cin : Bool)
    (prefixes : Nat → CarryPair)
    (valid : ∀ n, n ≤ w → prefixes n = carryBlock (wordCarryPairs x y) 0 n)
    (n : Nat) (hn : n ≤ w) :
    (x.setWidth n).toNat + (y.setWidth n).toNat + cin.toNat =
      (sumFromCarries x y cin prefixes n).toNat + 2 ^ n * (carryApply (prefixes n) cin).toNat := by
  induction n with
  | zero => simp [sumFromCarries, BitVec.toNat_zero_length, valid 0 hn, carryBlock, carryApply,
      carryIdentity]
  | succ n ih =>
    have hn' : n ≤ w := Nat.le_trans (Nat.le_succ n) hn
    specialize ih hn'
    have hx := congrArg BitVec.toNat (BitVec.setWidth_succ (i := n) x)
    have hy := congrArg BitVec.toNat (BitVec.setWidth_succ (i := n) y)
    have column := fullAdder_correct (x.getLsbD n) (y.getLsbD n) (carryApply (prefixes n) cin)
    have hout : carryApply (prefixes (n + 1)) cin =
        (fullAdder (x.getLsbD n) (y.getLsbD n) (carryApply (prefixes n) cin)).2 := by
      rw [valid (n + 1) hn, valid n hn', carryBlock, Nat.zero_add, carryApply_compose,
        wordCarryPairs, carryBit_apply]
    have weighted := congrArg (fun value : Nat => 2 ^ n * value) column
    simp only [Nat.mul_add, ← Nat.mul_assoc] at weighted
    simp only [BitVec.toNat_cons', Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ n)] at hx hy
    simp only [sumFromCarries, hout, BitVec.toNat_cons', Nat.shiftLeft_eq, Nat.pow_succ,
      Nat.mul_comm _ (2 ^ n)]
    omega

/-- **Source:** Russinoff, Chapter 8, Lemmas 8.9 and 8.14.
**Statement:** Any network computing every low-prefix pair up to the word width gives the
exact unsigned sum and carry-out.
**Proof:** Induct on the prefix length using the one-column weighted identity.
**Formalization:** State the partial-word identity over `Nat` and instantiate it at width `w`. -/
theorem addFromPrefixes_correct {w : Nat} (x y : BitVec w) (cin : Bool)
    (prefixes : Nat → CarryPair)
    (valid : ∀ n, n ≤ w → prefixes n = carryBlock (wordCarryPairs x y) 0 n) :
    x.toNat + y.toNat + cin.toNat =
      (addFromPrefixes x y cin prefixes).1.toNat + 2 ^ w * (addFromPrefixes x y cin prefixes).2.toNat := by
  simpa only [addFromPrefixes, BitVec.setWidth_eq] using
    sumFromCarries_correct x y cin prefixes valid w (Nat.le_refl w)

/-- **Source:** Russinoff, Chapter 8, §8.1, carry-lookahead adder.
**Definition:** Compute the generate/propagate expressions for all low prefixes and assemble
their sum word and carry.
**Rationale:** The expanded carry for each prefix can be evaluated independently.
**Formalization:** Specialize `addFromPrefixes` to `carryLookahead`. -/
def addLookahead {w : Nat} (x y : BitVec w) (cin : Bool) : BitVec w × Bool :=
  addFromPrefixes x y cin (carryLookahead (wordCarryPairs x y) 0)

/-- **Source:** Russinoff, Chapter 8, §8.1, carry-lookahead adder.
**Statement:** The carry-lookahead adder returns the exact sum word and carry at every width.
**Proof:** Each expanded prefix equals its contiguous-block pair.
**Formalization:** Apply `addFromPrefixes_correct` with `carryLookahead_eq`. -/
theorem addLookahead_correct {w : Nat} (x y : BitVec w) (cin : Bool) :
    x.toNat + y.toNat + cin.toNat =
      (addLookahead x y cin).1.toNat + 2 ^ w * (addLookahead x y cin).2.toNat :=
  addFromPrefixes_correct x y cin _ fun n _ => carryLookahead_eq (wordCarryPairs x y) 0 n

/-!
For example, the low bits of `101₂` and `011₂` generate a carry. Each higher
column has exactly one set input bit and propagates that carry. This gives
`000₂` and a final carry, representing 8.

```lean
import FormalArithmetic.Add.Lookahead

#eval FormalArithmetic.Add.addLookahead (0b101 : BitVec 3) 0b011 false
-- (0x0#3, true)
```
-/

end FormalArithmetic.Add
