import FormalArithmetic.Add.Lookahead

/-!
# Parallel prefix networks

For the most significant sum bit, the carry may depend on every lower
column. A ripple chain visits them in order. A parallel-prefix network
combines summaries of adjacent intervals in a tree and reuses the
summaries to obtain *every* prefix carry. The diagrams below compute
the same addition. Trace where an interval is first available and how
many other columns use it to see what distinguishes the four layouts.

## How to read the diagrams

Columns run from least significant on the left to most significant
on the right. A numbered circle is one $(g,p)$ pair from the two
operand bits. An open circle passes the previous pair through.
A filled circle joins the pair from directly above with the lower
block arriving on the orange arrow. At the end, column $i$ describes
all bits from 0 through $i$. Applying its pair to the original
carry-in gives the carry into bit $i+1$.

For example, add $0111_2+0001_2$ with carry-in zero. Column 0
generates a carry. Columns 1 and 2 pass it through, so the prefixes
ending at columns 0, 1, and 2 all give carry one. Column 3 clears
the carry. XOR each column's propagate bit with the carry entering
that column to obtain $1000_2$ and final carry zero.

All four constructions prove the same interval contract. The diagrams
show the work required to establish those intervals. A join computes
the same two Boolean formulas at any stage, so different schedules can
share subexpressions and have different wiring without changing the sum.

## What the wiring costs

Russinoff's Figure 8.7 compares depth, area, and fan-out of the
prefix graphs. Count filled nodes on the longest dependency path to
measure depth, count all joins as a proxy for area, and count how
many consumers read a shared pair to measure its fan-out. These
counts concern the carry network. A gate-level implementation also
computes the input pairs and uses the final carry wires to form the
sum. A join can at most double the maximum span available from the
previous level, so the prefix covering $2^d$ columns needs at least
$d$ levels. The examples below show the design choices at that scale.

Brent and Kung explain why a chip designer might choose extra levels
of prefix logic to obtain a regular layout with fewer connections.
Brent’s copy includes a correction to the original Figure 5.
[A Regular Layout for Parallel Adders](https://doi.org/10.1109/TC.1982.1675982) ·
[Open paper and figure correction](https://maths-people.anu.edu.au/brent/pub/pub060.html)
-/

namespace FormalArithmetic.Add

private theorem joinBlocks (bits : Nat → CarryPair) (lo mid hi : Nat)
    (hlo : lo ≤ mid) (hhi : mid ≤ hi) :
    carryCompose (carryBlock bits mid (hi - mid)) (carryBlock bits lo (mid - lo)) =
      carryBlock bits lo (hi - lo) := by
  have hm : lo + (mid - lo) = mid := by omega
  have hh : mid - lo + (hi - mid) = hi - lo := by omega
  simpa only [hm, hh] using carryBlock_append bits lo (mid - lo) (hi - mid)

private def lowPrefixes (node : Nat → CarryPair) : Nat → CarryPair
  | 0 => carryIdentity
  | i + 1 => node i

/-!
## Ladner–Fischer

At depth $d$, each column carries the pair for the prefix inside its
aligned block of size $2^d$. In the first half of a doubled block, the
previous result already starts in the right place. In the second half,
join the previous result with the full prefix ending at the last column
of the first half. Several columns can consume that same pair.
At width four, columns 2 and 3 both use the pair at column 1 from
the previous stage.

![Four-bit Ladner–Fischer diagram. Stage one joins adjacent pairs. In stage two the prefix ending at column 1 feeds both upper columns.](reader-figure:ladner-fischer-4)

In an eight-column version, the pair for columns 0 through 3
feeds each of the four joins in the upper half at the last level.
The shared boundary keeps the network at minimum depth, but the
signal has many destinations. That fan-out becomes important on
larger words. Follow Definition 8.5 and Figure 8.9 through
`FormalArithmetic.Add.ladnerFischer`. Its interval in `ladnerFischer_eq` starts at
the nearest aligned block boundary. At the final level the boundary
is column 0, giving `addLadnerFischer_correct`.
-/

/-- **Source:** Russinoff, Chapter 8, Definition 8.5 and Figure 8.9.
**Definition:** Evaluate a Ladner–Fischer prefix at the given depth and column.
**Rationale:** Columns in the upper half share the lower half's boundary prefix.
**Formalization:** Align the current column down to a multiple of the block size. -/
def ladnerFischer (bits : Nat → CarryPair) : Nat → Nat → CarryPair
  | 0, i => bits i
  | d + 1, i =>
    let half := 2 ^ d
    let offset := i % (2 ^ (d + 1))
    if offset < half then ladnerFischer bits d i
    else
      carryCompose (ladnerFischer bits d i)
        (ladnerFischer bits d (i - offset + half - 1))

/-- **Source:** Russinoff, Chapter 8, Lemma 8.16.
**Statement:** The computed interval starts at the base of the aligned block.
**Proof:** Compare the column offset with the midpoint, then join the two adjacent blocks
in the upper-half case.
**Formalization:** Use the remainder modulo the block size to align the start. -/
theorem ladnerFischer_eq (bits : Nat → CarryPair) (d i : Nat) :
    ladnerFischer bits d i =
      carryBlock bits (i - i % (2 ^ d)) (i % (2 ^ d) + 1) := by
  induction d generalizing i with
  | zero => rw [ladnerFischer, Nat.pow_zero, Nat.mod_one, Nat.sub_zero, carryBlock_singleton]
  | succ d ih =>
    let half := 2 ^ d
    let offset := i % (half * 2)
    have halfPos : 0 < half := Nat.two_pow_pos d
    have offsetLt : offset < half * 2 := Nat.mod_lt _ (by omega)
    have offsetLe : offset ≤ i := Nat.mod_le _ _
    have smaller : i % half = offset % half :=
      (Nat.mod_mod_of_dvd i (show half ∣ half * 2 from ⟨2, rfl⟩)).symm
    simp only [ladnerFischer, Nat.pow_succ]
    change (if offset < half then ladnerFischer bits d i
      else carryCompose (ladnerFischer bits d i) (ladnerFischer bits d (i - offset + half - 1))) =
        carryBlock bits (i - offset) (offset + 1)
    by_cases low : offset < half
    · rw [ite_eq_left low, ih, smaller, Nat.mod_eq_of_lt low]
    · rw [ite_eq_right low, ih i, ih (i - offset + half - 1)]
      have hiOffset : i % half = offset - half := by
        rw [smaller, Nat.mod_eq_sub_mod (Nat.le_of_not_gt low), Nat.mod_eq_of_lt (by omega)]
      have loOffset : (i - offset + half - 1) % half = half - 1 := by
        have divides : half ∣ i - offset := by
          exact Nat.dvd_trans ⟨2, rfl⟩ (Nat.dvd_sub_mod i)
        obtain ⟨q, hq⟩ := divides
        rw [show i - offset + half - 1 = (i - offset) + (half - 1) by omega, hq,
          Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hiOffset, loOffset]
      have hmid : i - (offset - half) = i - offset + half := by omega
      have hlo : i - offset + half - 1 - (half - 1) = i - offset := by omega
      rw [hmid, hlo]
      simpa only [show i + 1 - (i - offset + half) = offset - half + 1 by omega,
        show i - offset + half - (i - offset) = half - 1 + 1 by omega,
        show i + 1 - (i - offset) = offset + 1 by omega] using
        joinBlocks bits (i - offset) (i - offset + half) (i + 1) (by omega) (by omega)

/-- **Source:** Russinoff, Chapter 8, Corollary 8.17.
**Definition:** Add two words at the power-of-two width for a Ladner–Fischer network.
**Rationale:** Each node at the final depth gives a low prefix of the inputs.
**Formalization:** Assemble the result with `addFromPrefixes`. -/
def addLadnerFischer (d : Nat) (x y : BitVec (2 ^ d)) (cin : Bool) : BitVec (2 ^ d) × Bool :=
  addFromPrefixes x y cin (lowPrefixes (ladnerFischer (wordCarryPairs x y) d))

/-- **Source:** Russinoff, Chapter 8, Corollary 8.17.
**Statement:** The Ladner–Fischer network returns the exact sum and carry-out.
**Proof:** Every aligned block starts at zero at the last stage.
**Formalization:** Apply `addFromPrefixes_correct`. -/
theorem addLadnerFischer_correct (d : Nat) (x y : BitVec (2 ^ d)) (cin : Bool) :
    x.toNat + y.toNat + cin.toNat =
      (addLadnerFischer d x y cin).1.toNat + 2 ^ (2 ^ d) * (addLadnerFischer d x y cin).2.toNat := by
  apply addFromPrefixes_correct
  intro n hn
  cases n with
  | zero => rfl
  | succ i =>
    rw [lowPrefixes, ladnerFischer_eq, Nat.mod_eq_of_lt (by omega : i < 2 ^ d), Nat.sub_self]

/-!
## Kogge–Stone

A stage doubles the largest interval that a column can see. Its two
children are the previous prefix at the same column and the prefix a
half-block to its right. Near the low end there is no earlier column
at that distance, so the result already reaches the beginning.
At width four, the first stage joins at columns 1, 2, and 3. In the
second stage columns 2 and 3 reach back by two columns.

![Four-bit Kogge–Stone diagram. Arrows join adjacent columns in the first stage and columns two apart in the second stage.](reader-figure:kogge-stone-4)

At four columns, notice the first-level join in column 2. It forms
the window covering columns 1 and 2. The next level joins this
window with column 0, while the join in column 3 reads the pair for
columns 0 and 1. This staggered reuse spreads the reads across the
previous level. It also creates more prefix nodes and wiring.
`FormalArithmetic.Add.koggeStone` follows Definition 8.6 and Figure 8.10.
`koggeStone_eq` proves that the sliding window stretches back
by the stage's span, stopping at column 0. This yields
`addKoggeStone_correct` at full depth.
-/

/-- **Source:** Russinoff, Chapter 8, Definition 8.6 and Figure 8.10.
**Definition:** Evaluate a Kogge–Stone prefix at the given depth and column.
**Rationale:** Combine two neighboring windows of the previous stage to double their reach.
**Formalization:** The stage offset is `2 ^ d`. -/
def koggeStone (bits : Nat → CarryPair) : Nat → Nat → CarryPair
  | 0, i => bits i
  | d + 1, i =>
    let half := 2 ^ d
    if i < half then koggeStone bits d i
    else carryCompose (koggeStone bits d i) (koggeStone bits d (i - half))

/-- **Source:** Russinoff, Chapter 8, Lemma 8.18.
**Statement:** The computed interval contains the latest `2 ^ d` columns up to column `i`,
clipped at zero.
**Proof:** Use the previous result directly near the low end and join adjacent intervals elsewhere.
**Formalization:** Truncated natural subtraction represents clipping at zero. -/
theorem koggeStone_eq (bits : Nat → CarryPair) (d i : Nat) :
    koggeStone bits d i =
      carryBlock bits (i + 1 - 2 ^ d) (i + 1 - (i + 1 - 2 ^ d)) := by
  induction d generalizing i with
  | zero => simp [koggeStone, carryBlock_singleton]
  | succ d ih =>
    let half := 2 ^ d
    have halfPos : 0 < half := Nat.two_pow_pos d
    simp only [koggeStone, Nat.pow_succ]
    change (if i < half then koggeStone bits d i
      else carryCompose (koggeStone bits d i) (koggeStone bits d (i - half))) =
        carryBlock bits (i + 1 - half * 2) (i + 1 - (i + 1 - half * 2))
    by_cases low : i < half
    · rw [ite_eq_left low, ih]
      change carryBlock bits (i + 1 - half) (i + 1 - (i + 1 - half)) = _
      rw [show i + 1 - half = 0 by omega, show i + 1 - half * 2 = 0 by omega]
    · rw [ite_eq_right low, ih i, ih (i - half)]
      change carryCompose
          (carryBlock bits (i + 1 - half) (i + 1 - (i + 1 - half)))
          (carryBlock bits (i - half + 1 - half) (i - half + 1 - (i - half + 1 - half))) = _
      rw [show i - half + 1 - half = i + 1 - half * 2 by omega,
        show i - half + 1 = i + 1 - half by omega]
      exact joinBlocks bits _ _ _ (by omega) (by omega)

/-- **Source:** Russinoff, Chapter 8, Corollary 8.19.
**Definition:** Add two words at the power-of-two width for a Kogge–Stone network.
**Rationale:** At the final depth the doubled window reaches the beginning for every column.
**Formalization:** Assemble the result with `addFromPrefixes`. -/
def addKoggeStone (d : Nat) (x y : BitVec (2 ^ d)) (cin : Bool) : BitVec (2 ^ d) × Bool :=
  addFromPrefixes x y cin (lowPrefixes (koggeStone (wordCarryPairs x y) d))

/-- **Source:** Russinoff, Chapter 8, Corollary 8.19.
**Statement:** The Kogge–Stone network returns the exact sum and carry-out.
**Proof:** Every final window reaches column zero.
**Formalization:** Apply `addFromPrefixes_correct`. -/
theorem addKoggeStone_correct (d : Nat) (x y : BitVec (2 ^ d)) (cin : Bool) :
    x.toNat + y.toNat + cin.toNat =
      (addKoggeStone d x y cin).1.toNat + 2 ^ (2 ^ d) * (addKoggeStone d x y cin).2.toNat := by
  apply addFromPrefixes_correct
  intro n hn
  cases n with
  | zero => rfl
  | succ i =>
    rw [lowPrefixes, koggeStone_eq, Nat.sub_eq_zero_of_le hn, Nat.sub_zero]

/-!
## Brent–Kung

The reduction stage joins two halves only at the last column of each
aligned block. At its end, each column has the pair for the largest
aligned block ending there. The distribution stage joins that result
to the completed prefix before the block.
At width four, the reduction levels complete prefixes at columns 1
and 3. Distributing the prefix from column 1 to column 2 fills the
one remaining gap.

![Four-bit Brent–Kung diagram. Reduction joins at columns 1 and 3, then completes column 3. Distribution joins column 2 with the completed column 1.](reader-figure:brent-kung-4)

An aligned block of size $2^d$ ends at column $i$ exactly when $2^d$
divides $i+1$. We use this divisibility test directly. For columns in
the network, the largest aligned block can be capped at the maximum
stage depth because $i+1$ cannot exceed the word width.

At eight columns the aligned block ending at column 5 contains
columns 4 and 5, since $6$ is divisible by 2 and its largest
power-of-two divisor is 2. This block joins the prefix at column 3
to finish column 5. The distribution phase may add dependencies
after reduction, but reusing aligned blocks this way saves joins
in the graph. In Definition 8.7 and Figure 8.11, `alignedSpan`
gives the block width, `brentKungReduce` builds the blocks, and
`FormalArithmetic.Add.brentKung` distributes the completed prefixes.
`addBrentKung_correct` connects that schedule to the sum.
-/

/-- **Source:** Russinoff, Chapter 8, Definition 8.7.
**Definition:** The largest power of two up to the stage limit that divides the endpoint.
**Rationale:** Such an endpoint can end an aligned reduction block of that size.
**Formalization:** Test each power down to one, which divides every endpoint. -/
def alignedSpan (endpoint : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => if 2 ^ (d + 1) ∣ endpoint then 2 ^ (d + 1) else alignedSpan endpoint d

/-- **Source:** Russinoff, Chapter 8, Definitions 8.7–8.8.
**Statement:** The aligned span is always positive.
**Proof:** It is a power of two or the previous stage's positive span.
**Formalization:** Use this bound to justify decreasing distribution indices. -/
theorem alignedSpan_pos (endpoint d : Nat) : 0 < alignedSpan endpoint d := by
  induction d with
  | zero => exact Nat.zero_lt_one
  | succ d ih =>
    by_cases aligned : 2 ^ (d + 1) ∣ endpoint
    · rw [alignedSpan, ite_eq_left aligned]
      exact Nat.two_pow_pos _
    · rwa [alignedSpan, ite_eq_right aligned]

private theorem alignedSpan_dvd (endpoint d : Nat) : alignedSpan endpoint d ∣ endpoint := by
  induction d with
  | zero => exact Nat.one_dvd _
  | succ d ih =>
    by_cases aligned : 2 ^ (d + 1) ∣ endpoint
    · rwa [alignedSpan, ite_eq_left aligned]
    · rwa [alignedSpan, ite_eq_right aligned]

private theorem alignedSpan_eq_of_dvd (endpoint d : Nat) (aligned : 2 ^ d ∣ endpoint) :
    alignedSpan endpoint d = 2 ^ d := by
  cases d with
  | zero => rfl
  | succ d => rw [alignedSpan, ite_eq_left aligned]

/-- **Source:** Russinoff, Chapter 8, Definition 8.7 and Figure 8.11.
**Definition:** Evaluate the reduction stage of a Brent–Kung network.
**Rationale:** A stage joins adjacent blocks only at an aligned endpoint.
**Formalization:** At stage `d + 1`, test whether `2 ^ (d + 1)` divides `i + 1`. -/
def brentKungReduce (bits : Nat → CarryPair) : Nat → Nat → CarryPair
  | 0, i => bits i
  | d + 1, i =>
    if 2 ^ (d + 1) ∣ i + 1 then
      carryCompose (brentKungReduce bits d i) (brentKungReduce bits d (i - 2 ^ d))
    else brentKungReduce bits d i

private theorem brentKungReduce_eq (bits : Nat → CarryPair) (d i : Nat) :
    brentKungReduce bits d i =
      carryBlock bits (i + 1 - alignedSpan (i + 1) d) (alignedSpan (i + 1) d) := by
  induction d generalizing i with
  | zero => simp [brentKungReduce, alignedSpan, carryBlock_singleton]
  | succ d ih =>
    by_cases aligned : 2 ^ (d + 1) ∣ i + 1
    · rw [brentKungReduce, ite_eq_left aligned, alignedSpan_eq_of_dvd _ _ aligned]
      let half := 2 ^ d
      have halfPos : 0 < half := Nat.two_pow_pos d
      have bothFit : half * 2 ≤ i + 1 := by
        rw [← Nat.pow_succ]
        exact Nat.le_of_dvd (by omega) aligned
      have alignedHi : half ∣ i + 1 :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ d)) aligned
      have alignedLo : half ∣ i - half + 1 := by
        rw [show i - half + 1 = i + 1 - half by omega]
        exact Nat.dvd_sub alignedHi (Nat.dvd_refl _)
      rw [ih i, ih (i - half), alignedSpan_eq_of_dvd _ _ alignedHi,
        alignedSpan_eq_of_dvd _ _ alignedLo, Nat.pow_succ]
      change carryCompose (carryBlock bits (i + 1 - half) half)
        (carryBlock bits (i - half + 1 - half) half) =
          carryBlock bits (i + 1 - half * 2) (half * 2)
      rw [show i - half + 1 - half = i + 1 - half * 2 by omega]
      simpa only [show i + 1 - (i + 1 - half) = half by omega,
        show i + 1 - half - (i + 1 - half * 2) = half by omega,
        show i + 1 - (i + 1 - half * 2) = half * 2 by omega] using
        joinBlocks bits (i + 1 - half * 2) (i + 1 - half) (i + 1) (by omega) (by omega)
    · rw [brentKungReduce, ite_eq_right aligned, alignedSpan, ite_eq_right aligned, ih]

/-- **Source:** Russinoff, Chapter 8, Definition 8.7 and Figure 8.11.
**Definition:** Evaluate the full prefix ending at `i` in a Brent–Kung network.
**Rationale:** Extend each completed aligned block with the prefix preceding it.
**Formalization:** Recursion on the column stops when the aligned block starts at zero. -/
def brentKung (bits : Nat → CarryPair) (d i : Nat) : CarryPair :=
  let span := alignedSpan (i + 1) d
  let upper := brentKungReduce bits d i
  if i < span then upper else carryCompose upper (brentKung bits d (i - span))
termination_by i
decreasing_by
  have spanPos := alignedSpan_pos (i + 1) d
  dsimp [span] at *
  omega

/-- **Source:** Russinoff, Chapter 8, Lemma 8.22.
**Statement:** The Brent–Kung pair covers every column up to and including the given one.
**Proof:** Join the aligned block with the preceding prefix using induction on the column.
**Formalization:** The bounded aligned span is positive and divides the endpoint. -/
theorem brentKung_eq (bits : Nat → CarryPair) (d i : Nat) :
    brentKung bits d i = carryBlock bits 0 (i + 1) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [brentKung]
    let span := alignedSpan (i + 1) d
    have spanPos : 0 < span := alignedSpan_pos _ _
    have spanFit : span ≤ i + 1 := Nat.le_of_dvd (by omega) (alignedSpan_dvd _ _)
    by_cases whole : i < span
    · rw [ite_eq_left whole, brentKungReduce_eq]
      have h : span = i + 1 := by omega
      change carryBlock bits (i + 1 - span) span = _
      rw [h, Nat.sub_self]
    · rw [ite_eq_right whole, brentKungReduce_eq, ih _ (show i - span < i by omega)]
      change carryCompose (carryBlock bits (i + 1 - span) span)
        (carryBlock bits 0 (i - span + 1)) = _
      rw [show i - span + 1 = i + 1 - span by omega]
      simpa only [Nat.sub_zero, show i + 1 - (i + 1 - span) = span by omega] using
        joinBlocks bits 0 (i + 1 - span) (i + 1) (by omega) (by omega)

/-- **Source:** Russinoff, Chapter 8, Lemma 8.22.
**Definition:** Add two words at the power-of-two width for a Brent–Kung network.
**Rationale:** The reduction and distribution stages supply all required prefixes.
**Formalization:** Assemble the result with `addFromPrefixes`. -/
def addBrentKung (d : Nat) (x y : BitVec (2 ^ d)) (cin : Bool) : BitVec (2 ^ d) × Bool :=
  addFromPrefixes x y cin (lowPrefixes (brentKung (wordCarryPairs x y) d))

/-- **Source:** Russinoff, Chapter 8, Lemma 8.22.
**Statement:** The Brent–Kung network returns the exact sum and carry-out.
**Proof:** Each distributed pair covers the full low prefix for its column.
**Formalization:** Apply `addFromPrefixes_correct`. -/
theorem addBrentKung_correct (d : Nat) (x y : BitVec (2 ^ d)) (cin : Bool) :
    x.toNat + y.toNat + cin.toNat =
      (addBrentKung d x y cin).1.toNat + 2 ^ (2 ^ d) * (addBrentKung d x y cin).2.toNat := by
  apply addFromPrefixes_correct
  intro n _
  cases n with
  | zero => rfl
  | succ i => exact brentKung_eq _ _ i

/-!
## Han–Carlson

The hybrid network starts with $k$ Brent–Kung reduction levels. The
columns at the ends of the resulting $2^k$-column blocks then participate
in $d-k$ sliding-window levels. Finally, columns inside those blocks
extend their shorter aligned block with the preceding prefix. At $k=0$
the network uses only sliding windows. At $k=d$ it uses reduction and
distribution as in Brent–Kung.

The eight-column example uses $k=1$. It first reduces adjacent
pairs to the odd columns. Two sliding-window levels compute only at
those endpoints. One distribution level gives the missing prefixes
at columns 2, 4, and 6. At width four this choice of $k$ would give
the same joins as Brent–Kung. Width eight shows the difference.

![Eight-bit Han–Carlson diagram with one reduction level. Odd columns receive the reduction and sliding-window joins. The final row distributes to columns 2, 4, and 6.](reader-figure:han-carlson-8)

At eight columns with $k=1$, the sliding-window part has four
active endpoints, the odds 1, 3, 5, and 7. Once the prefix at 5
is available, column 6 only needs to extend it by its own pair.
The extra distribution work buys fewer active columns in the
dense middle of the network. Definition 8.8 and Figure 8.12 specify
the parameterized schedule. `hanCarlsonReduce` covers the
reduction and window phases, and `FormalArithmetic.Add.hanCarlson` fills in the
intervening columns. `addHanCarlson_correct` proves the whole
sum under the stage bound $k\le d$.
-/

/-- **Source:** Russinoff, Chapter 8, Definition 8.8 and Figure 8.12.
**Definition:** Evaluate the reduction and sliding-window stages of a Han–Carlson network.
**Rationale:** Only the aligned block endpoints participate in the sliding-window stage.
**Formalization:** Test divisibility by `2 ^ k` and then use the offset `2 ^ (k + d)`. -/
def hanCarlsonReduce (bits : Nat → CarryPair) (k : Nat) : Nat → Nat → CarryPair
  | 0, i => brentKungReduce bits k i
  | d + 1, i =>
    if 2 ^ k ∣ i + 1 then
      if i < 2 ^ (k + d) then hanCarlsonReduce bits k d i
      else carryCompose (hanCarlsonReduce bits k d i)
        (hanCarlsonReduce bits k d (i - 2 ^ (k + d)))
    else brentKungReduce bits k i

private theorem hanCarlsonReduce_not_aligned (bits : Nat → CarryPair) (k d i : Nat)
    (unaligned : ¬ 2 ^ k ∣ i + 1) :
    hanCarlsonReduce bits k d i = brentKungReduce bits k i := by
  cases d with
  | zero => rfl
  | succ d => rw [hanCarlsonReduce, ite_eq_right unaligned]

private theorem hanCarlsonReduce_eq (bits : Nat → CarryPair) (k d i : Nat)
    (aligned : 2 ^ k ∣ i + 1) :
    hanCarlsonReduce bits k d i =
      carryBlock bits (i + 1 - 2 ^ (k + d)) (i + 1 - (i + 1 - 2 ^ (k + d))) := by
  induction d generalizing i with
  | zero =>
    have enough := Nat.le_of_dvd (show 0 < i + 1 by omega) aligned
    rw [hanCarlsonReduce, brentKungReduce_eq, alignedSpan_eq_of_dvd _ _ aligned]
    change carryBlock bits (i + 1 - 2 ^ k) (2 ^ k) =
      carryBlock bits (i + 1 - 2 ^ k) (i + 1 - (i + 1 - 2 ^ k))
    rw [show i + 1 - (i + 1 - 2 ^ k) = 2 ^ k by omega]
  | succ d ih =>
    let half := 2 ^ (k + d)
    have halfPos : 0 < half := Nat.two_pow_pos _
    rw [hanCarlsonReduce, ite_eq_left aligned]
    change (if i < half then hanCarlsonReduce bits k d i
      else carryCompose (hanCarlsonReduce bits k d i) (hanCarlsonReduce bits k d (i - half))) =
        carryBlock bits (i + 1 - half * 2) (i + 1 - (i + 1 - half * 2))
    by_cases low : i < half
    · rw [ite_eq_left low, ih i aligned]
      change carryBlock bits (i + 1 - half) (i + 1 - (i + 1 - half)) = _
      rw [show i + 1 - half = 0 by omega, show i + 1 - half * 2 = 0 by omega]
    · have alignedEarlier : 2 ^ k ∣ i - half + 1 := by
        rw [show i - half + 1 = i + 1 - half by omega]
        exact Nat.dvd_sub aligned (Nat.pow_dvd_pow 2 (Nat.le_add_right k d))
      rw [ite_eq_right low, ih i aligned, ih (i - half) alignedEarlier]
      change carryCompose
          (carryBlock bits (i + 1 - half) (i + 1 - (i + 1 - half)))
          (carryBlock bits (i - half + 1 - half) (i - half + 1 - (i - half + 1 - half))) = _
      rw [show i - half + 1 - half = i + 1 - half * 2 by omega,
        show i - half + 1 = i + 1 - half by omega]
      exact joinBlocks bits _ _ _ (by omega) (by omega)

/-- **Source:** Russinoff, Chapter 8, Definition 8.8 and Figure 8.12.
**Definition:** Evaluate the full prefix ending at `i` in a Han–Carlson network.
**Rationale:** Block endpoints are already complete. Other columns join their shorter
aligned blocks to the preceding prefix.
**Formalization:** Use a bounded aligned span to determine the earlier column. -/
def hanCarlson (bits : Nat → CarryPair) (k d i : Nat) : CarryPair :=
  let span := alignedSpan (i + 1) k
  let upper := hanCarlsonReduce bits k (d - k) i
  if 2 ^ k ∣ i + 1 then upper
  else if i < span then upper else carryCompose upper (hanCarlson bits k d (i - span))
termination_by i
decreasing_by
  have spanPos := alignedSpan_pos (i + 1) k
  dsimp [span] at *
  omega

/-- **Source:** Russinoff, Chapter 8, Lemmas 8.23–8.25.
**Statement:** Every column of the power-of-two network has the correct prefix pair.
**Proof:** A sliding-window result reaches zero when it starts at an aligned endpoint.
At other columns apply the same block join as Brent–Kung.
**Formalization:** The hypothesis `k ≤ d` accounts for the number of levels in each stage. -/
theorem hanCarlson_eq (bits : Nat → CarryPair) (k d i : Nat)
    (hk : k ≤ d) (hi : i < 2 ^ d) :
    hanCarlson bits k d i = carryBlock bits 0 (i + 1) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [hanCarlson]
    by_cases aligned : 2 ^ k ∣ i + 1
    · rw [ite_eq_left aligned, hanCarlsonReduce_eq _ _ _ _ aligned,
        Nat.add_sub_of_le hk, Nat.sub_eq_zero_of_le (show i + 1 ≤ 2 ^ d by omega), Nat.sub_zero]
    · rw [ite_eq_right aligned, hanCarlsonReduce_not_aligned _ _ _ _ aligned, brentKungReduce_eq]
      let span := alignedSpan (i + 1) k
      have spanPos : 0 < span := alignedSpan_pos _ _
      have spanFit : span ≤ i + 1 := Nat.le_of_dvd (by omega) (alignedSpan_dvd _ _)
      by_cases whole : i < span
      · rw [ite_eq_left whole]
        have h : span = i + 1 := by omega
        change carryBlock bits (i + 1 - span) span = _
        rw [h, Nat.sub_self]
      · rw [ite_eq_right whole,
          ih _ (show i - span < i by omega) (show i - span < 2 ^ d by omega)]
        change carryCompose (carryBlock bits (i + 1 - span) span)
          (carryBlock bits 0 (i - span + 1)) = _
        rw [show i - span + 1 = i + 1 - span by omega]
        simpa only [Nat.sub_zero, show i + 1 - (i + 1 - span) = span by omega] using
          joinBlocks bits 0 (i + 1 - span) (i + 1) (by omega) (by omega)

/-- **Source:** Russinoff, Chapter 8, Lemma 8.25.
**Definition:** Add two words at the power-of-two width for a Han–Carlson network.
**Rationale:** The reduction, sliding-window, and distribution stages supply all low prefixes.
**Formalization:** Use `k` for the number of initial reduction levels. -/
def addHanCarlson (k d : Nat) (x y : BitVec (2 ^ d)) (cin : Bool) : BitVec (2 ^ d) × Bool :=
  addFromPrefixes x y cin (lowPrefixes (hanCarlson (wordCarryPairs x y) k d))

/-- **Source:** Russinoff, Chapter 8, Lemma 8.25.
**Statement:** The Han–Carlson network returns the exact sum and carry-out for `k ≤ d`.
**Proof:** Every final pair covers the full prefix at its column.
**Formalization:** Apply `addFromPrefixes_correct`. -/
theorem addHanCarlson_correct (k d : Nat) (hk : k ≤ d) (x y : BitVec (2 ^ d)) (cin : Bool) :
    x.toNat + y.toNat + cin.toNat =
      (addHanCarlson k d x y cin).1.toNat + 2 ^ (2 ^ d) * (addHanCarlson k d x y cin).2.toNat := by
  apply addFromPrefixes_correct
  intro n hn
  cases n with
  | zero => rfl
  | succ i => exact hanCarlson_eq _ _ _ i hk (by omega)

/-!
## Comparing the outputs

All four networks give the same sum and carry. For example, at width 4,
`1011₂` plus `0100₂` and a carry-in of 1 must give the all-zero word and
carry-out 1. The result has value $0+2^4=16$.

```lean
import FormalArithmetic.Add.ParallelPrefix

open FormalArithmetic.Add

#eval addLadnerFischer 2 0b1011 0b0100 true
#eval addKoggeStone 2 0b1011 0b0100 true
#eval addBrentKung 2 0b1011 0b0100 true
#eval addHanCarlson 1 2 0b1011 0b0100 true
-- Each prints (0x0#4, true).
```

The recursive definitions describe the children of each circuit node.
Evaluating nodes individually in Lean can recompute results shared by
multiple parents. A stage table can compute each such result once.
-/

end FormalArithmetic.Add
