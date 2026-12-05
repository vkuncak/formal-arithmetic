import FormalArithmetic.Add.CarrySave
import FormalArithmetic.Float.RootRounding
import FormalArithmetic.Model.DigitSchedule
import FormalArithmetic.Model.Language
import FormalArithmetic.SRT.Root4

/-!
# Two radix-four digits per square-root clock

Even a simple input such as $1/2$ has a square root with an infinite
binary expansion. The hardware only needs to locate the root between two
adjacent representable numbers and decide how to round it. A comparison
of squares can do that entirely with finite words. Each chosen digit
refines the partial root and updates the difference between its square
and the input. For the corresponding pencil-and-paper idea, see the
digit-by-digit examples in [Square root algorithms](https://en.wikipedia.org/wiki/Square_root_algorithms).

A single digit-selection table serves a wide range of inputs once powers
of four have been factored out. The design in Russinoff §§20.1–20.3 uses digits
$-2,-1,0,1,2$ on the normalized interval $[1/4,1)$.
For a significand in $[1,2)$, divide by four when the unbiased exponent is
even and by two when it is odd. The remaining scale is a power of four,
so it can be removed before iteration and restored to the root as a power
of two. The book makes its parity test on a biased exponent with odd bias.

The first digit is computed during setup. Two consecutive decisions use
one clock in the iterative hardware. For a five-digit operation, the
observations after reset, setup and the two iterative clocks therefore
correspond to digit counts 0, 1, 3 and 5. A finite run can hold the final
state whenever its digit budget is exhausted.

The partial root $Q$, position $u$ and scaled residual $R$ reconstruct
the original normalized radicand as $Q^2+uR$. Each decision shrinks $u$
by four. Only the first two decisions change the table row. Once set,
that row restricts the allowable partial roots and selects four
thresholds for the five signed digits. The highest accepted threshold
wins, including equality. The threshold at the first comparison is
special. For $x=3/8$ it permits digit $-1$ exactly at the boundary
and advances the partial root from 1 to $3/4$.

The word-level blocks below model this priority selector and the
carry-save remainder update. The boundary run uses the exact residual
as the estimate source. The RTL instead uses a small estimate formed
from the high bits of two redundant remainder rows. The directed
comparison assumptions in Lemma 20.4 state the contract of that
estimate path. Harris and colleagues derive selection thresholds
graphically and show how a radix-4 table can serve both division and
square root. Their diagrams explain the overlap between admissible
digits that makes truncated comparisons possible.
[Unified Digit Selection for Radix-4 Recurrence Division and Square Root](https://doi.org/10.1109/TC.2023.3305760)
([open manuscript](https://backend.orbit.dtu.dk/ws/files/345226023/Unified_Digit_Selection_for_Radix-4_Recurrence_Division_and_Square_Root.pdf)).
-/

namespace FormalArithmetic.Datapath.SquareRoot

open FormalArithmetic.Float
open FormalArithmetic.Model
open FormalArithmetic.Model.DigitSchedule
open FormalArithmetic.SRT

/-- **Source:** Russinoff, §§20.1–20.3.
**Definition:** The exponent moved from the root into the radicand normalization.
**Rationale:** Adjusting the exponent by one or two makes it both even and consistent with the selector’s normalized interval.
**Formalization:** Use unbiased exponent parity with Euclidean division. -/
def normalizationShift (e : Int) : Int := if e % 2 = 0 then 2 else 1

/-- **Source:** Russinoff, §§20.1–20.3.
**Definition:** Reduce a significand to the recurrence interval, using exponent parity.
**Rationale:** Both parity branches put the mantissa strictly below one.
**Formalization:** Scale down by the parity-dependent power of two. -/
def normalizedRadicand (m : Rat) (e : Int) : Rat :=
  m * binaryScale (-normalizationShift e)

/-- **Source:** Russinoff, §§20.1–20.3.
**Statement:** A normalized significand gives a radicand in the selector's interval.
**Proof:** Apply the bounds on the significand separately in the two parity branches.
**Formalization:** The range accepts the lower endpoint and excludes the upper endpoint. -/
theorem normalized_range (m : Rat) (e : Int) (lo : 1 ≤ m) (hi : m < 2) :
    1/4 ≤ normalizedRadicand m e ∧ normalizedRadicand m e < 1 := by
  unfold normalizedRadicand normalizationShift
  split
  · have h : binaryScale (-2) = (1/4 : Rat) := by decide +kernel
    rw [h]
    grind
  · have h : binaryScale (-1) = (1/2 : Rat) := by decide +kernel
    rw [h]
    grind

/-- **Source:** Russinoff, §§20.1–20.3.
**Statement:** Restoring the power of two to the square root restores its square to the
original floating-point magnitude (Lemma 20.2, using an unbiased exponent).
**Proof:** Combine powers of two and compute the exponent separately in the parity branches.
**Formalization:** Use exact rational scaling for positive and negative exponents. -/
theorem normalized_scale (m : Rat) (e : Int) :
    normalizedRadicand m e * binaryScale (e/2+1)^2 = m * binaryScale e := by
  have exp : -normalizationShift e + ((e/2+1)+(e/2+1)) = e := by
    unfold normalizationShift
    split <;> omega
  rw [normalizedRadicand, show binaryScale (e/2+1)^2 = _ * _ by
    rw [Rat.pow_succ, Rat.pow_one]]
  rw [← binaryScale_add, Rat.mul_assoc, ← binaryScale_add, exp]

/-- **Source:** Russinoff, §§20.1–20.3.
**Definition:** A normalized significand register has its binary point a given number of
fraction bits from the right. Its leading bit is one on the square-root path.
**Rationale:** A fixed-point significand word represents an exact dyadic rational.
**Formalization:** Read the unsigned integer value and multiply by the grid spacing. -/
def wordSignificand {fraction : Nat} (s : BitVec (fraction + 1)) : Rat :=
  (s.toNat : Rat) * binaryScale (-(fraction : Int))

/-- **Source:** Russinoff, §§20.1–20.3.
**Statement:** Parity normalization retains the input on a dyadic grid. The normalized
word represents an integer multiple of $2^{-p-2}$ for p fraction bits.
**Proof:** In the branch with a one-bit shift the numerator is doubled on the finer common grid.
**Formalization:** The grid spacing depends on the significand register width. -/
theorem normalized_word_grid {fraction : Nat} (s : BitVec (fraction + 1)) (e : Int) :
    ∃ n : Nat, normalizedRadicand (wordSignificand s) e =
      (n : Rat) * binaryScale (-(fraction : Int)-2) := by
  unfold normalizedRadicand wordSignificand normalizationShift
  split
  · exact ⟨s.toNat, by rw [Rat.mul_assoc, ← binaryScale_add]; rfl⟩
  · refine ⟨2*s.toNat, ?_⟩
    have exp : -(fraction : Int) + -1 = 1 + (-(fraction : Int)-2) := by omega
    rw [Rat.mul_assoc, ← binaryScale_add, exp, binaryScale_add, ← Rat.mul_assoc]
    have h : binaryScale 1 = (2 : Rat) := by decide +kernel
    rw [h, Rat.natCast_mul]
    grind

/-- **Source:** Russinoff, §§20.1–20.3.
**Definition:** Nine signed bits carry the estimate in units of 1/32. The extra low
bits compared with the RTL's seven-bit estimate make the unit conversion explicit.
**Rationale:** Use the threshold table’s integer units for the comparator inputs.
**Formalization:** A signed word also represents negative estimates in two’s-complement form. -/
abbrev Estimate := BitVec 9

private def constDigit (digit : Int) : Expr [.word 9] (.word 3) :=
  .lit (BitVec.ofInt 3 digit)

private def accept (row : Fin 9) (j col : Nat) : Expr [.word 9] .bit :=
  .unary .not (.binary .slt (.var .here) (.lit (BitVec.ofInt 9 (root4Threshold row j col))))

/-- **Source:** Russinoff, §§20.1–20.3.
**Definition:** Four signed comparators feeding a priority multiplexer. Scanning from the
largest digit preserves the upper-digit convention on threshold equality.
**Rationale:** The output is the largest digit whose comparison is accepted.
**Formalization:** Four signed comparisons drive four typed multiplexer nodes. -/
def selector (row : Fin 9) (j : Nat) : Expr [.word 9] (.word 3) :=
  .mux (accept row j 3) (constDigit 2)
    (.mux (accept row j 2) (constDigit 1)
      (.mux (accept row j 1) (constDigit 0)
        (.mux (accept row j 0) (constDigit (-1)) (constDigit (-2)))))

private theorem threshold_tail (row : Fin 9) (j col : Nat) :
    root4Threshold row (j+3) col = root4Threshold row 3 col := by
  unfold root4Threshold
  split <;> split <;> simp_all <;> omega

set_option maxRecDepth 10000 in
private theorem threshold_small : ∀ (j : Fin 4) (row : Fin 9) (col : Fin 4),
    (BitVec.ofInt 9 (root4Threshold row j.val col.val)).toInt =
      root4Threshold row j.val col.val := by decide +kernel

private theorem threshold_signed (row : Fin 9) (j col : Nat) (h : col < 4) :
    (BitVec.ofInt 9 (root4Threshold row j col)).toInt = root4Threshold row j col := by
  match j with
  | 0 => exact threshold_small 0 row ⟨col, h⟩
  | 1 => exact threshold_small 1 row ⟨col, h⟩
  | 2 => exact threshold_small 2 row ⟨col, h⟩
  | k+3 => rw [threshold_tail]; exact threshold_small 3 row ⟨col, h⟩

private theorem accept_eval (row : Fin 9) (j col : Nat) (h : col < 4) (a : Estimate) :
    (accept row j col).eval (Env.push a Env.empty) =
      decide (root4Threshold row j col ≤ a.toInt) := by
  simp [accept, Expr.eval, Unary.eval, Binary.eval, Env.push, BitVec.slt_eq_decide,
    threshold_signed row j col h]
  by_cases less : a.toInt < root4Threshold row j col
  · simp [less, show ¬root4Threshold row j col ≤ a.toInt by omega]
  · simp [less, show root4Threshold row j col ≤ a.toInt by omega]

/-- **Source:** Russinoff, §§20.1–20.3.
**Statement:** The lowered comparator network computes the Chapter 10 table decision at
every representable estimate, including exact equality at a threshold.
**Proof:** Use lowering correctness and the fact that all four thresholds fit in the estimate width.
**Formalization:** Decode the three-bit result as a signed integer. -/
theorem selector_correct (row : Fin 9) (j : Nat) (a : Estimate) :
    ((selector row j).lower.eval (Env.push a Env.empty)).toInt =
      root4Digit row j a.toInt := by
  rw [Expr.lower_correct]
  simp only [selector, Expr.eval, accept_eval row j 0 (by decide) a,
    accept_eval row j 1 (by decide) a, accept_eval row j 2 (by decide) a,
    accept_eval row j 3 (by decide) a, constDigit, decide_eq_true_eq, root4Digit, selectIndex]
  by_cases h3 : root4Threshold row j 3 ≤ a.toInt
  · rw [ite_eq_left h3, ite_eq_left h3]
    decide +kernel
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h2 : root4Threshold row j 2 ≤ a.toInt
  · rw [ite_eq_left h2, ite_eq_left h2]
    decide +kernel
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h1 : root4Threshold row j 1 ≤ a.toInt
  · rw [ite_eq_left h1, ite_eq_left h1]
    decide +kernel
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h0 : root4Threshold row j 0 ≤ a.toInt
  · rw [ite_eq_left h0, ite_eq_left h0]
    decide +kernel
  rw [ite_eq_right h0, ite_eq_right h0]
  decide +kernel

/-- **Source:** Russinoff, §§20.1–20.3.
**Definition:** Two 59-bit registers carry the remainder difference, in units of $2^{-55}$.
The representation is redundant and subtraction decodes it modulo $2^{59}$.
**Rationale:** A redundant encoding avoids a carry-propagating adder on the feedback path.
**Formalization:** Two 59-bit words store the carry and sum information. -/
structure RemainderRows where
  positive : BitVec 59
  negative : BitVec 59

/-- **Source:** Russinoff, §§20.1–20.3.
**Definition:** Decode the signed remainder on its exact fixed-point grid.
**Rationale:** The signed difference is the fixed-point remainder.
**Formalization:** Subtract modulo the word width before interpreting the sign bit. -/
def RemainderRows.decode (rows : RemainderRows) : Rat :=
  ((rows.positive - rows.negative).toInt : Rat) * binaryScale (-55)

/-- **Source:** Russinoff §20.2, the carry-save remainder update.
**Definition:** Apply one radix-four correction to a compact pair of rows.
**Rationale:** A positive digit inserts the carry required by the complemented correction.
**Formalization:** This combinational block works at every active remainder width. -/
def carrySaveUpdate {w : Nat} (positive negative correction : BitVec w)
    (positiveDigit : Bool) : BitVec w × BitVec w :=
  let epsilon : BitVec w := if positiveDigit then 1 else 0
  let compressed := Add.compress3 (4*positive) (~~~(4*negative)) (correction-epsilon)
  (2*compressed.2+epsilon, ~~~compressed.1)

/-- **Source:** Russinoff §20.2, Lemma 20.4(f).
**Statement:** The carry-save circuit preserves the remainder difference equation
modulo its active word width.
**Proof:** Reduce the exact compressor identity modulo the width and rewrite the
complement as a modular negation minus one.
**Formalization:** No signed-width bound is needed until the result is decoded. -/
theorem carrySaveUpdate_correct {w : Nat} (positive negative correction : BitVec w)
    (positiveDigit : Bool) :
    let next := carrySaveUpdate positive negative correction positiveDigit
    next.1-next.2 = 4*(positive-negative)+correction := by
  let epsilon : BitVec w := if positiveDigit then 1 else 0
  let c := Add.compress3 (4*positive) (~~~(4*negative)) (correction-epsilon)
  have eq := congrArg (BitVec.ofNat w)
    (Add.compress3_correct (4*positive) (~~~(4*negative)) (correction-epsilon))
  simp only [BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat] at eq
  have sum : 4*positive + ~~~(4*negative) + (correction-epsilon) = c.1+2*c.2 :=
    by simpa [c] using eq
  change 2*c.2+epsilon - ~~~c.1 = _
  simp only [BitVec.not_eq_neg_add] at sum ⊢
  grind only

/-- **Source:** Russinoff, §§20.1–20.3.
**Definition:** Form the new pair of rows by shifting and compressing three operands.
The positive-digit path uses the one's complement of its digit multiple and
inserts one at the carry output to complete the two's complement.
**Rationale:** A carry-save compressor combines the shifted remainder with the selected correction.
**Formalization:** The digit multiple enters as a word input; the inserted unit handles the complement convention. -/
def updateRows (rows : RemainderRows) (correction : BitVec 59) (positiveDigit : Bool) :
    RemainderRows :=
  let result := carrySaveUpdate rows.positive rows.negative correction positiveDigit
  ⟨result.1, result.2⟩

/-- **Source:** Russinoff, §§20.1–20.3.
**Statement:** The compressor encodes the radix-four remainder update before signed
fixed-point interpretation. This is the congruence in Lemma 20.4(f).
**Proof:** Use the compressor’s modulo sum identity and discharge the complement algebra on the word operations.
**Formalization:** The result holds for all 59-bit words and both signs of the selected digit. -/
theorem updateRows_correct (rows : RemainderRows) (correction : BitVec 59)
    (positiveDigit : Bool) :
    (updateRows rows correction positiveDigit).positive -
      (updateRows rows correction positiveDigit).negative =
      4 * (rows.positive - rows.negative) + correction :=
  carrySaveUpdate_correct rows.positive rows.negative correction positiveDigit

/-- **Source:** Russinoff, §20.2, Lemma 20.4(f).
**Statement:** When the updated remainder fits in a signed word, decoding
the carry-save update gives the exact rational recurrence.
**Proof:** Show that the modular result is the encoding of the mathematical
integer, then use its range to remove the wraparound.
**Formalization:** Pass the fixed-point correction as an integer in units of $2^{-55}$. -/
theorem updateRows_decode (rows : RemainderRows) (correction : Int) (positiveDigit : Bool)
    (lo : -2^58 ≤ 4*(rows.positive - rows.negative).toInt + correction)
    (hi : 4*(rows.positive - rows.negative).toInt + correction < 2^58) :
    (updateRows rows (BitVec.ofInt 59 correction) positiveDigit).decode =
      4 * rows.decode + (correction : Rat) * binaryScale (-55) := by
  let next := updateRows rows (BitVec.ofInt 59 correction) positiveDigit
  have encoded : next.positive - next.negative =
      BitVec.ofInt 59 (4*(rows.positive - rows.negative).toInt + correction) := by
    dsimp only [next]
    rw [updateRows_correct, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt]
    rfl
  change ((next.positive - next.negative).toInt : Rat) * _ = _
  rw [encoded, BitVec.toInt_ofInt_eq_self (by decide) lo hi]
  unfold RemainderRows.decode
  rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat]
  grind

/-- **Source:** Russinoff, §20.2, Lemma 20.4(e).
**Definition:** Append a signed digit to the root and to its predecessor.
**Rationale:** A negative digit uses the old predecessor as its high bits;
a digit of zero also borrows in the new predecessor.
**Formalization:** Modulo four gives the two low bits and multiplication by
four shifts the selected prefix. The integer model isolates this selection
from the placement of the fixed-point binary point. -/
def appendRootDigit (root predecessor digit : Int) : Int × Int :=
  ((if digit < 0 then predecessor else root) * 4 + digit % 4,
   (if digit ≤ 0 then predecessor else root) * 4 + (digit-1) % 4)

/-- **Source:** Russinoff, §20.2, Lemma 20.4(e).
**Statement:** The concatenation keeps both root prefixes correct.
**Proof:** Split by the signs relevant to each borrow and simplify the two-bit residue.
**Formalization:** The previous predecessor is one unit below the previous root. -/
theorem appendRootDigit_correct (root digit : Int) (lo : -2 ≤ digit) (hi : digit ≤ 2) :
    appendRootDigit root (root-1) digit = (4*root+digit, 4*root+digit-1) := by
  unfold appendRootDigit
  congr 1 <;> split <;> omega

/-- **Source:** Russinoff, §§20.1–20.3.
**Definition:** The root and the saved threshold row at a digit boundary.
**Rationale:** The next digit depends on the saved row as well as the arithmetic state.
**Formalization:** Pair a Chapter 10 numerical state with one of nine rows. -/
structure Registers where
  arithmetic : State
  row : Fin 9

/-- **Source:** Russinoff, §§20.1–20.3.
**Definition:** One decision using a supplied signed estimate in units of 1/32.
**Rationale:** Use the same selected digit to update both numerical and row state.
**Formalization:** Make the signed estimate an explicit input to the update. -/
def stepWithEstimate (j : Nat) (s : Registers) (estimate : Int) : Registers :=
  let digit := root4Digit s.row j estimate
  ⟨rootStep 4 s.arithmetic digit, root4NextRow s.row j digit⟩

/-- **Source:** Russinoff, §20.2.
**Definition:** Execute a digit using the lowered word selector.
**Rationale:** The signed three-bit output drives the root and row updates together.
**Formalization:** This decision uses an explicit nine-bit estimate input. -/
def stepWithWordEstimate (j : Nat) (s : Registers) (estimate : Estimate) : Registers :=
  let digit := ((selector s.row j).lower.eval (Env.push estimate Env.empty)).toInt
  ⟨rootStep 4 s.arithmetic digit, root4NextRow s.row j digit⟩

/-- **Source:** Russinoff, §20.2, Lemma 20.4(a).
**Statement:** The signed word-level decision gives the same digit transition as
the table definition for every estimate input word.
**Proof:** Rewrite the lowered selector with its correctness theorem.
**Formalization:** The correspondence includes both the numeric and row updates. -/
theorem stepWithWordEstimate_correct (j : Nat) (s : Registers) (estimate : Estimate) :
    stepWithWordEstimate j s estimate = stepWithEstimate j s estimate.toInt := by
  simp [stepWithWordEstimate, stepWithEstimate, selector_correct]

/-- **Source:** Russinoff, §20.2, Lemma 20.4(b).
**Definition:** The estimate's comparison agreement with the exact residual.
**Rationale:** A hit may underestimate its lower edge by one estimate unit.
**Formalization:** Express the two implications in units of 1/32 of the shifted remainder. -/
def Accurate (j : Nat) (s : Registers) (estimate : Int) : Prop :=
  (∀ i < 4, root4Threshold s.row j i ≤ estimate →
    ((root4Threshold s.row j i : Int) : Rat)-1 ≤ 128*s.arithmetic.remainder) ∧
  (∀ i < 4, ¬root4Threshold s.row j i ≤ estimate →
    128*s.arithmetic.remainder ≤ (root4Threshold s.row j i : Rat))

/-- **Source:** Russinoff, §20.2, Lemma 20.4(b,c).
**Statement:** A word estimate satisfying the directed comparisons preserves the
quadratic remainder bound at the next digit, including within a clock.
**Proof:** Use the selector correspondence and Chapter 10's admissibility theorem.
**Formalization:** The table-row envelope is the induction premise for a digit. -/
theorem stepWithWordEstimate_bound (j : Nat) (s : Registers) (estimate : Estimate)
    (valid : Root4RowValid s.row j s.arithmetic) (bound : RootBound (2/3) s.arithmetic)
    (accurate : Accurate j s estimate.toInt) :
    RootBound (2/3) (stepWithWordEstimate j s estimate).arithmetic := by
  rw [stepWithWordEstimate_correct]
  exact rootStep_bound 4 (2/3) _ _
    (root4_admissible _ _ _ _ valid bound accurate.1 accurate.2)

/-- **Source:** Russinoff, §§20.1–20.3.
**Definition:** The exact estimate source used in the reference run.
**Rationale:** Flooring the exact scaled residual preserves comparisons to integer thresholds.
**Formalization:** Pass the floor of 128 times the residual to the selector. -/
def step (j : Nat) (s : Registers) : Registers :=
  stepWithEstimate j s (128 * s.arithmetic.remainder).floor

/-- **Source:** Russinoff, §§20.1–20.3.
**Definition:** Number of decisions in the next clock. The setup clock performs one,
later clocks perform up to two, and an exhausted operation holds.
**Rationale:** The setup and iterative clocks have different digit capacities.
**Formalization:** Cap each clock’s capacity by the remaining digit budget. -/
def decisions (budget clock : Nat) : Nat :=
  match clock with
  | 0 => min budget 1
  | c+1 => min (budget - (2*c+1)) 2

/-- **Source:** Russinoff, §20.2.
**Statement:** Setup and each iterative clock advance through the planned count,
up to the available number of digits.
**Proof:** Add the next clock's capacity capped by the remaining budget.
**Formalization:** The first observed edge is clock one. -/
theorem decision_count (budget clock : Nat) :
    digitsBefore (decisions budget) (clock+1) = min budget (2*clock+1) := by
  induction clock with
  | zero => simp [digitsBefore, decisions]
  | succ clock ih =>
      rw [digitsBefore, ih, decisions]
      simp only [Nat.min_def]
      split <;> split <;> split <;> omega

/-- **Source:** Russinoff, §§20.1–20.3.
**Definition:** Read the registers at a clock boundary, beginning with the reset state.
**Rationale:** An observation records both components after all decisions scheduled in earlier clocks.
**Formalization:** Instantiate the shared digit scheduler with the reference step. -/
def observed (x : Rat) (budget clock : Nat) : Registers :=
  clockRun step (decisions budget) ⟨rootInit x, 8⟩ clock

private theorem digit_run (x : Rat) (j : Nat) :
    digitRun step ⟨rootInit x, 8⟩ j = ⟨root4 x j, root4Row x j⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
      simp only [digitRun, advance, Nat.zero_add] at ih ⊢
      rw [ih, root4_step, root4_row_succ]
      rfl

/-- **Source:** Russinoff, §§20.1–20.3.
**Statement:** The cycle observation exposes the exact reference state and its saved
row at the completed digit count. The same digit model also describes the
halfway point within an iterative clock.
**Proof:** Compose the digit-count correspondence with the Chapter 10 successor equations.
**Formalization:** The saved row and the arithmetic state are both preserved by regrouping. -/
theorem observed_eq (x : Rat) (budget clock : Nat) :
    let j := digitsBefore (decisions budget) clock
    observed x budget clock = ⟨root4 x j, root4Row x j⟩ := by
  dsimp only [observed]
  rw [clockRun_eq_digitRun]
  exact digit_run x _

/-- **Source:** Russinoff, §§20.1–20.3.
**Statement:** The root computation preserves the arithmetic identity at each observed
clock boundary.
**Proof:** Use the digit-boundary correspondence and the reference decoding identity.
**Formalization:** Reconstruct the input by exact rational arithmetic at each clock. -/
theorem observed_represents (x : Rat) (budget clock : Nat) :
    let s := (observed x budget clock).arithmetic
    s.value^2 + s.place * s.remainder = x := by
  rw [observed_eq]
  exact root4_represents x _

/-- **Source:** Russinoff, §§20.1–20.3.
**Statement:** At every boundary the normalized radicand lies between the squared
endpoints of the shrinking root interval (Lemma 20.7(a)).
**Proof:** Transfer the Chapter 10 bound through the correspondence at the completed digit count.
**Formalization:** The interval width depends on the observed state’s current position. -/
theorem observed_bounds (x : Rat) (lo : 1/4 ≤ x) (hi : x < 1) (budget clock : Nat) :
    let s := (observed x budget clock).arithmetic
    (s.value - (2/3)*s.place)^2 ≤ x ∧ x ≤ (s.value + (2/3)*s.place)^2 := by
  rw [observed_eq]
  dsimp only
  rw [root4_place]
  exact root4_squared_bounds x lo hi _

/-!
## From a state observation to a rounded result

The residual bound brackets the root before rounding. Chapter 7 defines
an odd-root reference through exact squared comparisons. With at least
two extra bits in that reference, its rounded value is between the
rounded endpoints of the observed state. If those endpoints round to the
same value, that value is the answer. This transfers the bound to a
rounding decision for every modeled rounding mode. The RTL has a separate
post-processing path for resolving cases where a wide bracket straddles a
rounding boundary.
-/

/-- **Source:** Russinoff, §20.3, Lemma 20.7(a), and §7.3, Lemma 7.17.
**Statement:** Rounding both ends of an observed root interval brackets the
rounded exact-reference answer for the normalized radicand.
**Proof:** Apply the Chapter 7 squared-bracket theorem to the endpoints
from the clock invariant.
**Formalization:** The odd-root reference has precision k+1, so k is at
least one larger than the target precision p. -/
theorem observed_round_bracket (mode : RoundingMode) (x : Rat)
    (lo : 1/4 ≤ x) (hi : x < 1) (budget clock p k : Nat)
    (prec : 0 < p) (guard : p+1 ≤ k) :
    let s := (observed x budget clock).arithmetic
    (roundPrecision mode p (s.value - (2/3)*s.place)).value ≤
      (roundPrecision mode p (rootApprox x k)).value ∧
    (roundPrecision mode p (rootApprox x k)).value ≤
      (roundPrecision mode p (s.value + (2/3)*s.place)).value := by
  let s := (observed x budget clock).arithmetic
  have pos : 0 < x := by grind
  have qpos : 1/2 ≤ s.value := by
    dsimp only [s]
    rw [observed_eq]
    exact (root4_run_bound x lo hi _).2.1
  have upos : 0 ≤ s.place := by
    dsimp only [s]
    rw [observed_eq]
    dsimp only
    rw [root4_place]
    exact Rat.pow_nonneg (by decide +kernel)
  have upperPos : 0 < s.value + (2/3)*s.place := by grind
  obtain ⟨lowerSquare, upperSquare⟩ := observed_bounds x lo hi budget clock
  refine rootApprox_round_bracket mode x _ _ p k pos upperPos prec guard ?_ ?_
  · simpa only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul] using lowerSquare
  · simpa only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul] using upperSquare

/-- **Source:** Russinoff, §§7.3 and 20.3.
**Statement:** If the interval endpoints round together, either gives
the rounded odd-root reference.
**Proof:** Collapse the rounded inequalities by antisymmetry.
**Formalization:** This is a sufficient condition measured from any observed clock. -/
theorem observed_rounded_agreement (mode : RoundingMode) (x : Rat)
    (lo : 1/4 ≤ x) (hi : x < 1) (budget clock p k : Nat)
    (prec : 0 < p) (guard : p+1 ≤ k)
    (agree : let s := (observed x budget clock).arithmetic
      (roundPrecision mode p (s.value - (2/3)*s.place)).value =
        (roundPrecision mode p (s.value + (2/3)*s.place)).value) :
    let s := (observed x budget clock).arithmetic
    (roundPrecision mode p (rootApprox x k)).value =
      (roundPrecision mode p (s.value - (2/3)*s.place)).value := by
  obtain ⟨low, high⟩ := observed_round_bracket mode x lo hi budget clock p k prec guard
  rw [← agree] at high
  exact Rat.le_antisymm high low

end FormalArithmetic.Datapath.SquareRoot
