import Init.Data.Rat.Lemmas

/-!
# Rounding to a binary grid

Dividing one by three gives an exact mathematical answer, yet no
finite binary word can hold it. Which word should a divider return,
and what should it report about the lost fraction? A rounding mode
answers the first question. An inexact flag answers the second.

On a grid with step $u>0$, every representable magnitude is an
integer multiple of $u$. Measure the input magnitude in grid steps and
write it as $q+r$, where $q$ is the integer floor and $0\le r<1$.
The candidates for the magnitude are $qu$ and $(q+1)u$. The mode
selects one, taking the sign of the input into account.

The guard bit says that the discarded part $r$ is at least one half.
The sticky bit says something remains after extracting that half, if any.
Together they distinguish exact inputs, values strictly below the midpoint,
midpoints, and values strictly above the midpoint. At a tie, nearest-even
increments the magnitude only when $q$ is odd. Odd rounding increments an
even $q$ when anything was discarded.

For example, with $u=1/2$, the value $5/4$ is a midpoint. Its lower grid
index is $2$, so nearest-even gives $1$ while nearest-away gives $3/2$.
For input $-5/4$, upward rounding gives $-1$ and downward rounding gives
$-3/2$. In either case the inexact flag is set.

## What the rounder has to remember

A datapath can send just three bits from the magnitude to its rounding
decision, namely the low bit of the retained index, the guard bit, and
the sticky bit. The sign is a separate input. Every rational tail in
the same row of this table has the same effect on the supported modes.

| Guard | Sticky | Fraction of a grid step discarded | Inexact |
| --- | --- | --- | --- |
| 0 | 0 | Zero | No |
| 0 | 1 | Above zero and below one half | Yes |
| 1 | 0 | Exactly one half | Yes |
| 1 | 1 | Above one half | Yes |

The increment acts on the **magnitude**. Toward positive infinity,
increment only a positive inexact input. Toward negative infinity,
increment only a negative inexact input. Odd rounding uses the inexact
column to set the retained low bit and can move an input toward either
adjacent endpoint. An even grid index has last retained bit zero
even when the step is a fraction.

Toward zero and toward negative infinity agree on every positive
input, so a negative example is essential when comparing these modes.
Russinoff §§6.1–6.5, Definitions 6.2–6.7 give the rules used here.
Wikipedia collects the common names for directed rounding and
tie-breaking. [Rounding](https://en.wikipedia.org/wiki/Rounding)

`roundGrid` supplies the exact rational reference and `roundIncrement`
is the Boolean decision. `roundIncrement_exact` proves that the bit
rule implements the rational comparisons.
`roundGrid_inexact_eq_valueChange` relates the discarded bits to
the returned value.

```lean
import FormalArithmetic.Float.Rounding
open FormalArithmetic.Float

#eval roundGrid .nearestEven (1 / 2) (5 / 4)
#eval roundGrid .towardNegative (1 / 2) (-5 / 4)
```
-/

namespace FormalArithmetic.Float

/-- **Source:** Russinoff, Chapter 6, §§6.1–6.5.
**Definition:** The seven rounding modes analyzed in the chapter.
**Rationale:** Direction, tie rule, and odd rounding determine which grid
endpoint to choose.
**Formalization:** A finite enumeration used by both rational and word rounding. -/
inductive RoundingMode where
  | towardZero
  | awayFromZero
  | nearestEven
  | nearestAway
  | toOdd
  | towardPositive
  | towardNegative
  deriving DecidableEq, Repr

/-- **Source:** Russinoff, Chapter 6, §6.5.
**Definition:** A rounded rational and the flag indicating a discarded nonzero part.
**Rationale:** An exact input is unchanged by each mode.
**Formalization:** The flag is computed from the same bits as the round-up decision. -/
structure Rounded where
  value : Rat
  inexact : Bool
  deriving DecidableEq, Repr

/-- **Source:** Russinoff, Chapter 6, Definitions 6.2–6.7 and §6.5.
**Definition:** Decide whether to increment a retained magnitude.
**Rationale:** Guard and sticky distinguish the four possible cases of the tail.
The sign only affects upward and downward rounding.
**Formalization:** The parity argument is true for an odd retained magnitude. -/
def roundIncrement (mode : RoundingMode) (negative odd guard sticky : Bool) : Bool :=
  match mode with
  | .towardZero => false
  | .awayFromZero => guard || sticky
  | .nearestEven => guard && (sticky || odd)
  | .nearestAway => guard
  | .toOdd => (guard || sticky) && !odd
  | .towardPositive => (guard || sticky) && !negative
  | .towardNegative => (guard || sticky) && negative

/-- **Source:** Russinoff, Chapter 6, §6.5.
**Definition:** Compute the guard and sticky bits of a discarded fraction.
**Rationale:** The guard encodes one half. Sticky detects any rest after that half.
**Formalization:** The returned pair represents a fraction in the interval `[0,1)`. -/
def guardSticky (fraction : Rat) : Bool × Bool :=
  let guard := decide ((1 / 2 : Rat) ≤ fraction)
  (guard, decide (fraction ≠ (if guard then (1 / 2 : Rat) else 0)))

private theorem half_pos : 0 < (1 / 2 : Rat) := by
  rw [Rat.div_def]
  exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr (by decide))

private theorem exact_tail (fraction : Rat) :
    ((guardSticky fraction).1 || (guardSticky fraction).2) = decide (fraction ≠ 0) := by
  by_cases h : (1 / 2 : Rat) ≤ fraction
  · have hp : 0 < fraction := Std.lt_of_lt_of_le half_pos h
    simp [guardSticky, h, Rat.ne_of_gt hp]
  · simp [guardSticky, h]

/-- **Source:** Russinoff, Chapter 6, Definitions 6.2–6.7 and §6.5.
**Definition:** Round to equally spaced grid points with the supplied positive step.
**Rationale:** Applying the increment rule to the floored magnitude selects the
adjacent grid point specified by the mode.
**Formalization:** Rational floor computes the retained index exactly and the
fractional part supplies guard and sticky. -/
def roundGrid (mode : RoundingMode) (step input : Rat) : Rounded :=
  let negative := decide (input < 0)
  let scaled := (if negative then -input else input) / step
  let index := scaled.floor
  let (guard, sticky) := guardSticky (scaled - index)
  let increment := roundIncrement mode negative (decide (index % 2 = 1)) guard sticky
  let magnitude := ((index + (increment.toNat : Int) : Int) : Rat) * step
  ⟨if negative then -magnitude else magnitude, guard || sticky⟩

/-- **Source:** Russinoff, Chapter 6, Definitions 6.2–6.7.
**Statement:** The bit decision agrees with comparing the exact tail to zero
and one half, including parity and the directed modes.
**Proof:** Split at the half threshold, with a separate midpoint case.
**Formalization:** The test concerns a retained integer and its discarded rational tail. -/
theorem roundIncrement_exact (mode : RoundingMode) (negative odd : Bool) (tail : Rat) :
    roundIncrement mode negative odd (guardSticky tail).1 (guardSticky tail).2 =
      match mode with
      | .towardZero => false
      | .awayFromZero => decide (tail ≠ 0)
      | .nearestEven => decide ((1 / 2 : Rat) < tail) ||
          (decide (tail = (1 / 2 : Rat)) && odd)
      | .nearestAway => decide ((1 / 2 : Rat) ≤ tail)
      | .toOdd => decide (tail ≠ 0) && !odd
      | .towardPositive => decide (tail ≠ 0) && !negative
      | .towardNegative => decide (tail ≠ 0) && negative := by
  cases mode
  case towardZero => rfl
  case awayFromZero => exact exact_tail tail
  case nearestEven =>
    by_cases eq : tail = (1 / 2 : Rat)
    · subst tail
      simp [roundIncrement, guardSticky]
    · by_cases lt : tail < (1 / 2 : Rat)
      · have hle : ¬ (1 / 2 : Rat) ≤ tail := Rat.not_le.mpr lt
        have hgt : ¬ (1 / 2 : Rat) < tail := Rat.not_lt.mpr (Rat.le_of_lt lt)
        simp [roundIncrement, guardSticky, eq, hle, hgt]
      · have le : (1 / 2 : Rat) ≤ tail := Rat.not_lt.mp lt
        have gt : (1 / 2 : Rat) < tail := Rat.lt_of_le_of_ne le (Ne.symm eq)
        simp [roundIncrement, guardSticky, eq, le, gt]
  case nearestAway => rfl
  case toOdd => simp only [roundIncrement, exact_tail]
  case towardPositive => simp only [roundIncrement, exact_tail]
  case towardNegative => simp only [roundIncrement, exact_tail]

/-- **Source:** Russinoff, Chapter 6, §§6.1–6.5.
**Statement:** The inexact flag reports precisely whether the scaled magnitude
has a nonzero fractional part.
**Proof:** The guard and sticky bits are both clear exactly when the tail is zero.
**Formalization:** The equation is independent of the mode. -/
theorem roundGrid_inexact (mode : RoundingMode) (step input : Rat) :
    (roundGrid mode step input).inexact =
      let scaled := (if input < 0 then -input else input) / step
      decide (scaled ≠ (scaled.floor : Rat)) := by
  have hsub (a b : Rat) : a - b = 0 ↔ a = b := by
    constructor
    · intro h
      simpa [Rat.sub_add_cancel, Rat.zero_add] using congrArg (· + b) h
    · rintro rfl
      exact Rat.sub_self
  simp only [roundGrid, exact_tail]
  by_cases h : input < 0 <;> simp [h, hsub]

private theorem rounded_endpoint (negative increment : Bool) (index : Int) (step : Rat) :
    let signed := fun (x : Rat) => if negative then -x else x
    signed (((index + (increment.toNat : Int) : Int) : Rat) * step) =
      signed ((index : Rat) * step) ∨
    signed (((index + (increment.toNat : Int) : Int) : Rat) * step) =
      signed (((index + 1 : Int) : Rat) * step) := by
  cases increment <;> simp

/-- **Source:** Russinoff, Chapter 6, §§6.1–6.5.
**Statement:** The rounded value is one of the two grid points adjacent to the
scaled magnitude, with the original sign applied.
**Proof:** The increment bit adds either zero or one to the retained index.
**Formalization:** The grid candidates are stated using exact rational floor. -/
theorem roundGrid_endpoints (mode : RoundingMode) (step input : Rat) :
    let negative := decide (input < 0)
    let scaled := (if negative then -input else input) / step
    let index := scaled.floor
    let lower := (index : Rat) * step
    let upper := ((index + 1 : Int) : Rat) * step
    (roundGrid mode step input).value = (if negative then -lower else lower) ∨
    (roundGrid mode step input).value = (if negative then -upper else upper) := by
  dsimp only [roundGrid]
  exact rounded_endpoint _ _ _ _

private theorem guardSticky_zero : guardSticky 0 = (false, false) := by
  have h := Rat.not_le.mpr half_pos
  simp [guardSticky, h]

private theorem roundIncrement_zero (mode : RoundingMode) (negative odd : Bool) :
    roundIncrement mode negative odd false false = false := by
  cases mode <;> cases negative <;> cases odd <;> rfl

/-- **Source:** Russinoff, Chapter 6, §§6.1–6.5.
**Statement:** An exact signed grid multiple is returned unchanged with its
inexact flag clear.
**Proof:** Dividing the input magnitude by the step gives an integer, so both
discarded bits vanish and the mode never increments.
**Formalization:** The integer witness includes negative values, and the step is
assumed nonzero to cancel multiplication against division. -/
theorem roundGrid_onGrid (mode : RoundingMode) (step : Rat) (nonzero : step ≠ 0) (index : Int) :
    roundGrid mode step ((index : Rat) * step) = ⟨(index : Rat) * step, false⟩ := by
  have hneg : -((index : Rat) * step) = ((-index : Int) : Rat) * step := by
    rw [Rat.intCast_neg, Rat.neg_mul]
  have hfloor : (-(index : Rat)).floor = -index := by
    rw [← Rat.intCast_neg, Rat.floor_intCast]
  by_cases h : (index : Rat) * step < 0
  · simp [roundGrid, h, hneg, Rat.mul_div_cancel nonzero, hfloor, Rat.sub_self, guardSticky_zero,
      roundIncrement_zero]
    rw [Rat.neg_mul, Rat.neg_neg]
  · simp [roundGrid, h, Rat.mul_div_cancel nonzero, Rat.sub_self, guardSticky_zero, roundIncrement_zero]

/-- **Source:** Russinoff, Chapter 6, §§6.1–6.5 and Corollary 6.96.
**Statement:** The inexact flag is true precisely when rounding changed the input.
**Proof:** An exact multiple is fixed. Conversely, the rounded output is a multiple,
so an input equal to its rounded output must already be exact.
**Formalization:** The proof extracts a signed integer grid index. -/
theorem roundGrid_inexact_eq_valueChange (mode : RoundingMode) (step input : Rat)
    (nonzero : step ≠ 0) :
    (roundGrid mode step input).inexact = decide ((roundGrid mode step input).value ≠ input) := by
  have hfix (index : Int) (h : input = (index : Rat) * step) :
      roundGrid mode step input = ⟨input, false⟩ := by
    rw [h, roundGrid_onGrid _ _ nonzero]
  have grid_iff : (roundGrid mode step input).inexact = false ↔
      (roundGrid mode step input).value = input := by
    constructor
    · intro h
      have hindex := roundGrid_inexact mode step input
      rw [h] at hindex
      have exact : (if input < 0 then -input else input) / step =
          (((if input < 0 then -input else input) / step).floor : Rat) := by
        simpa using hindex.symm
      have hx := congrArg (fun (q : Rat) => q * step) exact
      rw [Rat.div_mul_cancel nonzero] at hx
      by_cases sign : input < 0
      · simp only [sign, ite_true] at hx
        have hs := congrArg Neg.neg hx
        rw [Rat.neg_neg, ← Rat.neg_mul, ← Rat.intCast_neg] at hs
        rw [hfix _ hs]
      · simp only [sign, ite_false] at hx
        rw [hfix _ hx]
    · intro h
      let neg := decide (input < 0)
      let q := (((if neg then -input else input) / step)).floor
      obtain ⟨index, hi⟩ : ∃ index : Int,
          input = if neg then -((index : Rat) * step) else (index : Rat) * step :=
        (roundGrid_endpoints mode step input).elim
          (fun lo => ⟨q, h.symm.trans lo⟩) (fun up => ⟨q + 1, h.symm.trans up⟩)
      cases hn : neg
      · simp only [hn, Bool.false_eq_true, ite_false] at hi
        rw [hfix index hi]
      · simp only [hn, ite_true, ← Rat.neg_mul, ← Rat.intCast_neg] at hi
        rw [hfix (-index) hi]
  by_cases h : (roundGrid mode step input).value = input
  · simp [h, grid_iff.mpr h]
  · have h' : (roundGrid mode step input).inexact = true := by
      cases value : (roundGrid mode step input).inexact
      · exact False.elim (h (grid_iff.mp value))
      · rfl
    simp [h, h']

end FormalArithmetic.Float
