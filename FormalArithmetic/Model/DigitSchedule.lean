import Init

/-!
# Digit steps and clock cycles

A digit recurrence describes one mathematical update. A circuit can perform
several of these updates within one clock cycle. Radix-8 floating-point division
in Chapter 18 computes a first digit and then combines two updates per cycle.
The radix-4 square-root and radix-2 division designs in Chapters 20 and 21
combine two and three updates, respectively. A final cycle may also hold the
state or perform fewer digit updates.

Here `digits clock` is the number of digit steps executed during the clock
starting at `clock`. `digitsBefore digits clock` is the index of the digit state
visible at that clock boundary. For example, with the first clock executing one
digit and all later clocks executing two, clock observations 0, 1, 2, and 3
correspond to digit states 0, 1, 3, and 5. A digit update may inspect its digit
index to handle special initial or final iterations.
-/

namespace FormalArithmetic.Model.DigitSchedule

/-- **Source:** Chapters 18, 20, and 21, digit recurrence and clock grouping.
**Definition:** Apply `count` digit updates starting at digit index `first`.
**Rationale:** Several arithmetic updates can occur before the next clock edge.
**Formalization:** Each update receives its index in the full digit sequence. -/
def advance {State : Type} (step : Nat → State → State) (first : Nat)
    (state : State) : Nat → State
  | 0 => state
  | count + 1 => step (first + count) (advance step first state count)

/-- **Source:** Chapters 18, 20, and 21, successive recurrence states.
**Definition:** Obtain the state after `digit` updates from the initial state.
**Rationale:** Inductive arithmetic invariants use the completed digit count.
**Formalization:** Start the indexed update sequence at zero. -/
def digitRun {State : Type} (step : Nat → State → State) (initial : State)
    (digit : Nat) : State :=
  advance step 0 initial digit

/-- **Source:** Chapters 18, 20, and 21, clock schedules.
**Definition:** Count the digit updates completed before a clock observation.
**Rationale:** A shorter or initial clock can compute fewer digits than a full cycle.
**Formalization:** Sum the scheduled updates over completed clocks. -/
def digitsBefore (digits : Nat → Nat) : Nat → Nat
  | 0 => 0
  | clock + 1 => digitsBefore digits clock + digits clock

/-- **Source:** Chapters 18, 20, and 21, clock schedules.
**Definition:** Observe the state at a clock boundary after the scheduled updates.
**Rationale:** The clock boundary makes the registered output available for a theorem.
**Formalization:** Start each group at the digit index reached by the preceding clocks. -/
def clockRun {State : Type} (step : Nat → State → State) (digits : Nat → Nat)
    (initial : State) : Nat → State
  | 0 => initial
  | clock + 1 =>
    advance step (digitsBefore digits clock) (clockRun step digits initial clock) (digits clock)

/-- **Source:** Chapters 18, 20, and 21, grouping successive digit updates.
**Statement:** Splitting a run into adjacent groups preserves its result.
**Proof:** Induct over the number of updates in the second group.
**Formalization:** Addition of counts aligns the indices passed to the step. -/
theorem advance_add {State : Type} (step : Nat → State → State) (first : Nat)
    (state : State) (left right : Nat) :
    advance step first state (left + right) =
      advance step (first + left) (advance step first state left) right := by
  induction right with
  | zero => simp [advance]
  | succ right ih =>
    simpa [Nat.add_succ, advance, Nat.add_assoc] using
      congrArg (step (first + (left + right))) ih

/-- **Source:** Chapters 18, 20, and 21, grouping successive digit updates.
**Statement:** Each clock observation equals the corresponding state of the digit recurrence.
**Proof:** Induct on completed clocks and compose the last group of updates.
**Formalization:** `digitsBefore` translates the clock index to a digit index. -/
theorem clockRun_eq_digitRun {State : Type} (step : Nat → State → State)
    (digits : Nat → Nat) (initial : State) (clock : Nat) :
    clockRun step digits initial clock = digitRun step initial (digitsBefore digits clock) := by
  induction clock with
  | zero => rfl
  | succ clock ih =>
    simp only [clockRun, digitsBefore, ih, digitRun]
    simpa using
      (advance_add step 0 initial (digitsBefore digits clock) (digits clock)).symm

/-- **Source:** Chapters 18, 20, and 21, digit-level invariants.
**Statement:** A relation preserved by each digit step holds at every clock boundary.
**Proof:** Rewrite to the digit trace and induct on the number of completed digits.
**Formalization:** The predicate sees both the digit count and the observed state. -/
theorem clockRun_invariant {State : Type} (step : Nat → State → State)
    (digits : Nat → Nat) (initial : State) (invariant : Nat → State → Prop)
    (initial_ok : invariant 0 initial)
    (step_ok : ∀ digit state, invariant digit state → invariant (digit + 1) (step digit state))
    (clock : Nat) :
    invariant (digitsBefore digits clock) (clockRun step digits initial clock) := by
  rw [clockRun_eq_digitRun]
  generalize digitsBefore digits clock = digit
  induction digit with
  | zero => exact initial_ok
  | succ digit ih =>
    simpa [digitRun, advance] using step_ok digit (digitRun step initial digit) ih

end FormalArithmetic.Model.DigitSchedule
