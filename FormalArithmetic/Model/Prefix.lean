import FormalArithmetic.Model.Language
import FormalArithmetic.Add.ParallelPrefix

/-!
# A Kogge–Stone word-level model

How far can a carry travel through a four-bit adder? Adding `0111` and
`0001` flips every sum bit. A prefix adder answers the carry question for a
whole block of columns at once. Its *generate* flag says that the block
produces an outgoing carry with carry-in zero. Its *propagate* flag says
that a carry entering the block will pass through. A pair of word buses
stores those flags for every endpoint, beginning with `x & y` and
`x ^ y` for single columns.

Each level doubles the span a column can consult. At distance $2^d$,
all joins read the preceding pair of buses. Updating the columns in place
would let a join at one column consume the result of a join at the same
level, changing the dependency graph in Figure 8.10. Trace the arrows from
one row to the next in the four-bit circuit below. The rows show logic
depth, and the joins within each row can evaluate in parallel.

![Four-bit Kogge–Stone adder. The first join level uses distance one, and the second uses distance two.](reader-figure:kogge-stone-4)

At the low end of a bus, a join can reach past column zero. The missing
lower block has the neutral pair $(0,1)$, which leaves the available block
unchanged. Two word shifts align the lower buses for all joins at once.
The generate shift already inserts zero in the vacated positions. A low
mask inserts the ones required on the propagate bus.
-/

namespace FormalArithmetic.Model

private abbrev TwoWords (w : Nat) : List Ty := [.word w, .word w]

private abbrev FinalWords (w : Nat) : List Ty := [.word w, .word w, .word w, .bit]

private def twoWordEnv {w : Nat} (first second : BitVec w) : Env (TwoWords w) :=
  Env.push first (Env.push second Env.empty)

private def finalEnv {w : Nat} (g p inputParity : BitVec w) (cin : Bool) :
    Env (FinalWords w) :=
  Env.push g (Env.push p (Env.push inputParity (Env.push cin Env.empty)))

private def startExpressions (w : Nat) :
    Expr (TwoWords w) (.word w) × Expr (TwoWords w) (.word w) :=
  let x := Expr.var (.here : Ref (TwoWords w) (.word w))
  let y := Expr.var (.there .here : Ref (TwoWords w) (.word w))
  (.binary .wand x y, .binary .wxor x y)

/-- **Source:** Russinoff, §8.2, Definition 8.6 and Figure 8.10, with the word-level modeling
constructs of Chapter 15.
**Definition:** The generate and propagate expressions for one Kogge–Stone stage.
**Rationale:** A shift aligns earlier blocks with the columns that join them.
**Formalization:** Use a constant low mask for the absent propagate inputs. -/
def koggeStage (w distance : Nat) :
    Expr (TwoWords w) (.word w) × Expr (TwoWords w) (.word w) :=
  let g := Expr.var (.here : Ref (TwoWords w) (.word w))
  let p := Expr.var (.there .here : Ref (TwoWords w) (.word w))
  let neutral := Expr.lit (BitVec.ofNat w (2 ^ distance - 1))
  (.binary .wor g (.binary .wand p (.unary (.shl distance) g)),
    .binary .wand p (.binary .wor (.unary (.shl distance) p) neutral))

/-- **Source:** Russinoff, §8.2, Definition 8.6 and Chapter 15, §15.2.
**Definition:** Evaluate both expressions of a stage using its previous pair of words.
**Rationale:** The two outputs share the old input environment.
**Formalization:** A Lean pair carries the two returned registers. -/
def runKoggeStage {w : Nat} (distance : Nat) (g p : BitVec w) : BitVec w × BitVec w :=
  let stage := koggeStage w distance
  let values : Env (TwoWords w) := twoWordEnv g p
  (stage.1.eval values, stage.2.eval values)

/-- **Source:** Russinoff, §15.6 and §8.2, Definition 8.6.
**Statement:** Lowering the two stage expressions preserves the generate and propagate outputs.
**Proof:** Apply the language's lowering theorem to both expressions in the same environment.
**Formalization:** Neither graph reads the other graph's output. -/
theorem loweredKoggeStage_eq {w : Nat} (distance : Nat) (g p : BitVec w) :
    let stage := koggeStage w distance
    let values : Env (TwoWords w) := twoWordEnv g p
    (stage.1.lower.eval values, stage.2.lower.eval values) = runKoggeStage distance g p := by
  simp [runKoggeStage, Expr.lower_correct]

private def pairAt {w : Nat} (stage : BitVec w × BitVec w) (i : Nat) : Add.CarryPair :=
  (stage.1.getLsbD i, stage.2.getLsbD i)

private theorem stageBit {w : Nat} (distance : Nat) (g p : BitVec w) (i : Nat) (hi : i < w) :
    pairAt (runKoggeStage distance g p) i =
      if i < distance then pairAt (g, p) i
      else Add.carryCompose (pairAt (g, p) i) (pairAt (g, p) (i - distance)) := by
  change ((g ||| (p &&& (g <<< distance))).getLsbD i,
      (p &&& ((p <<< distance) ||| BitVec.ofNat w (2 ^ distance - 1))).getLsbD i) = _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and]
  by_cases low : i < distance
  · simp [low, pairAt]
  · simp [low, pairAt, Add.carryCompose]

/-- **Source:** Russinoff, §8.2, Definition 8.6, and §15.5.
**Definition:** Evaluate the generate and propagate buses after a bounded number of stages.
**Rationale:** Each stage doubles the available span using only its previous stage's buses.
**Formalization:** The stage count determines the bound and the shifts are fixed by the stage number. -/
def runKoggeLevels {w : Nat} (x y : BitVec w) : Nat → BitVec w × BitVec w
  | 0 =>
    let initial := startExpressions w
    (initial.1.eval (twoWordEnv x y), initial.2.eval (twoWordEnv x y))
  | d + 1 =>
    let previous := runKoggeLevels x y d
    runKoggeStage (2 ^ d) previous.1 previous.2

private theorem levelBit {w : Nat} (x y : BitVec w) (d i : Nat) (hi : i < w) :
    pairAt (runKoggeLevels x y d) i = Add.koggeStone (Add.wordCarryPairs x y) d i := by
  induction d generalizing i with
  | zero =>
    change ((x &&& y).getLsbD i, (x ^^^ y).getLsbD i) =
      (x.getLsbD i && y.getLsbD i, Bool.xor (x.getLsbD i) (y.getLsbD i))
    simp [BitVec.getLsbD_xor]
  | succ d ih =>
    rw [runKoggeLevels, stageBit _ _ _ i hi, Add.koggeStone]
    by_cases low : i < 2 ^ d
    · simpa only [ite_eq_left low] using ih i hi
    · have near : i - 2 ^ d < w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
      simp only [ite_eq_right low]
      change Add.carryCompose (pairAt (runKoggeLevels x y d) i)
        (pairAt (runKoggeLevels x y d) (i - 2 ^ d)) = _
      rw [ih i hi, ih (i - 2 ^ d) near]

/-- **Source:** Russinoff, §8.2, Lemma 8.18.
**Statement:** At stage `d` each in-range column describes the latest `2 ^ d` columns,
clipped at the least significant end.
**Proof:** The word stage evaluates to the two-window recurrence, which already has the interval invariant.
**Formalization:** The interval's start and length specify an application of `carryBlock`. -/
theorem koggeLevel_interval {w : Nat} (x y : BitVec w) (d i : Nat) (hi : i < w) :
    ((runKoggeLevels x y d).1.getLsbD i, (runKoggeLevels x y d).2.getLsbD i) =
      Add.carryBlock (Add.wordCarryPairs x y) (i + 1 - 2 ^ d) (i + 1 - (i + 1 - 2 ^ d)) := by
  change pairAt (runKoggeLevels x y d) i = _
  rw [levelBit x y d i hi, Add.koggeStone_eq]

/-!
## The last carries and the sum

Once every column knows how the entire prefix below it handles a carry,
one incoming bit suffices to finish the addition. Apply all final
generate/propagate pairs to the circuit's carry-in in parallel. Shifting
the resulting carry-out word up by one places each bit in its receiving
column. Insert the original carry-in at bit zero and XOR these incoming
carries with the original parity word to form the sum. The most significant
carry-out is the extra output bit.
-/

private def finishExpressions (w : Nat) :
    Expr (FinalWords w) (.word w) × Expr (FinalWords w) .bit :=
  let g := Expr.var (.here : Ref (FinalWords w) (.word w))
  let p := Expr.var (.there .here : Ref (FinalWords w) (.word w))
  let inputParity := Expr.var (.there (.there .here) : Ref (FinalWords w) (.word w))
  let cin := Expr.var (.there (.there (.there .here)) : Ref (FinalWords w) .bit)
  let outgoing := Expr.binary .wor g (.binary .wand p (.mux cin (.lit (BitVec.allOnes w)) (.lit 0)))
  let incoming := Expr.binary .wor (.unary (.shl 1) outgoing) (.mux cin (.lit 1) (.lit 0))
  (.binary .wxor inputParity incoming, .unary (.bitAt (w - 1)) outgoing)

/-- **Source:** Russinoff, §8.2, parallel prefix adder steps 3–4 and Figure 8.10.
**Definition:** Evaluate the word-level Kogge–Stone program at width `2 ^ d`.
**Rationale:** The final stage provides every prefix, from which the output expressions obtain
the sum and carry.
**Formalization:** Evaluate the expressions in environments holding the stage or final registers. -/
def modelKoggeStone (d : Nat) (x y : BitVec (2 ^ d)) (cin : Bool) : BitVec (2 ^ d) × Bool :=
  let result := runKoggeLevels x y d
  let finish := finishExpressions (2 ^ d)
  let values : Env (FinalWords (2 ^ d)) := finalEnv result.1 result.2 (x ^^^ y) cin
  (finish.1.eval values, finish.2.eval values)

private def outgoingWord {w : Nat} (output : BitVec w × BitVec w) (cin : Bool) : BitVec w :=
  output.1 ||| (output.2 &&& (if cin then BitVec.allOnes w else 0))

private theorem outgoingBit {w : Nat} (output : BitVec w × BitVec w) (cin : Bool)
    (i : Nat) (hi : i < w) :
    (outgoingWord output cin).getLsbD i = Add.carryApply (pairAt output i) cin := by
  cases cin <;> simp [outgoingWord, hi, Add.carryApply, pairAt]

private def incomingWord {w : Nat} (output : BitVec w × BitVec w) (cin : Bool) : BitVec w :=
  (outgoingWord output cin <<< 1) ||| (if cin then 1 else 0)

private theorem incomingBit_zero {w : Nat} (output : BitVec w × BitVec w) (cin : Bool)
    (hw : 0 < w) : (incomingWord output cin).getLsbD 0 = cin := by
  cases cin <;> simp [incomingWord, hw]

private theorem incomingBit_succ {w : Nat} (output : BitVec w × BitVec w) (cin : Bool)
    (i : Nat) (hi : i + 1 < w) :
    (incomingWord output cin).getLsbD (i + 1) = (outgoingWord output cin).getLsbD i := by
  cases cin <;> simp [incomingWord, hi] <;> rfl

private def busPrefixes {w : Nat} (output : BitVec w × BitVec w) : Nat → Add.CarryPair
  | 0 => Add.carryIdentity
  | i + 1 => pairAt output i

private theorem modelKogge_fromPrefixes (d : Nat) (x y : BitVec (2 ^ d)) (cin : Bool) :
    modelKoggeStone d x y cin =
      Add.addFromPrefixes x y cin (busPrefixes (runKoggeLevels x y d)) := by
  let output := runKoggeLevels x y d
  have widthPos : 0 < 2 ^ d := Nat.two_pow_pos _
  change ((x ^^^ y) ^^^ incomingWord output cin, (outgoingWord output cin).getLsbD (2 ^ d - 1)) = _
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    change ((x ^^^ y) ^^^ incomingWord output cin).getLsbD i =
      (Add.addFromPrefixes x y cin (busPrefixes output)).1.getLsbD i
    rw [Add.addFromPrefixes_sumBit x y cin (busPrefixes output) i hi]
    simp only [BitVec.getLsbD_xor]
    cases i with
    | zero => simp [incomingBit_zero output cin widthPos, busPrefixes, Add.carryApply, Add.carryIdentity,
        Add.fullAdder, Bool.bne_assoc]
    | succ i => simp [incomingBit_succ output cin i hi, outgoingBit output cin i (by omega),
        busPrefixes, Add.fullAdder, Bool.bne_assoc]
  · change (outgoingWord output cin).getLsbD (2 ^ d - 1) =
      Add.carryApply (busPrefixes output (2 ^ d)) cin
    rw [outgoingBit output cin _ (by omega)]
    have width : 2 ^ d = (2 ^ d - 1) + 1 := by omega
    have same : busPrefixes output (2 ^ d) = pairAt output (2 ^ d - 1) :=
      congrArg (busPrefixes output) width
    rw [same]

private def directPrefixes {w : Nat} (x y : BitVec w) (d : Nat) : Nat → Add.CarryPair
  | 0 => Add.carryIdentity
  | i + 1 => Add.koggeStone (Add.wordCarryPairs x y) d i

/-- **Source:** Russinoff, §8.2, Corollary 8.19 and Chapter 15.
**Statement:** The word-level program has the same result as the Kogge–Stone adder.
**Proof:** Compare the final carry prefixes and use the shared sum and carry specification.
**Formalization:** The depth may be zero, giving a one-bit word. -/
theorem modelKoggeStone_eq (d : Nat) (x y : BitVec (2 ^ d)) (cin : Bool) :
    modelKoggeStone d x y cin = Add.addKoggeStone d x y cin := by
  rw [modelKogge_fromPrefixes]
  let actual := busPrefixes (runKoggeLevels x y d)
  let expected := directPrefixes x y d
  change Add.addFromPrefixes x y cin actual = Add.addFromPrefixes x y cin expected
  have same (i : Nat) (hi : i ≤ 2 ^ d) : actual i = expected i := by
    cases i with
    | zero => rfl
    | succ i => exact levelBit x y d i (by omega)
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    rw [Add.addFromPrefixes_sumBit x y cin actual i hi, Add.addFromPrefixes_sumBit x y cin expected i hi,
      same i (Nat.le_of_lt hi)]
  · exact congrArg (fun pair => Add.carryApply pair cin) (same _ (Nat.le_refl _))

/-- **Source:** Russinoff, §8.2, Figure 8.10.
**Statement:** The word-level program returns the exact unsigned sum and carry.
**Proof:** Apply the arithmetic theorem for the equivalent Kogge–Stone network.
**Formalization:** The carry-out has weight `2 ^ (2 ^ d)`. -/
theorem modelKoggeStone_correct (d : Nat) (x y : BitVec (2 ^ d)) (cin : Bool) :
    x.toNat + y.toNat + cin.toNat =
      (modelKoggeStone d x y cin).1.toNat + 2 ^ (2 ^ d) * (modelKoggeStone d x y cin).2.toNat := by
  rw [modelKoggeStone_eq]
  exact Add.addKoggeStone_correct d x y cin

/-!
## Trace the four-bit circuit

Read the bits of each bus from right to left to see column 0 first.
For inputs `0111₂` and `0001₂`, the initial buses are `(0001,0110)`.
The first level joins columns one apart and gives `(0011,0100)`.
The second joins columns two apart and gives `(0111,0000)`.
With a zero carry-in, the carry-out bits from columns 0, 1, and 2
become the carry-ins to columns 1, 2, and 3. The resulting sum is
`1000₂` and the last carry is zero.

```lean
import FormalArithmetic.Model.Prefix
open FormalArithmetic.Model

#eval (List.range 3).map (runKoggeLevels (0b0111 : BitVec 4) 0b0001)
#eval modelKoggeStone 2 (0b0111 : BitVec 4) 0b0001 false
```
-/

end FormalArithmetic.Model
