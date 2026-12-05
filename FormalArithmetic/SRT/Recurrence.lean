import Std

/-!
# SRT digit recurrences

Long division can commit to the wrong digit if it estimates a
remainder from too few leading bits. SRT gives the selector some room
by admitting negative digits. A later digit can bring an overestimate
back down. The proof tracks exactly how much of the input remains to
be explained by the digits chosen so far.

For a dividend $x$ and divisor $d$, let $Q$ be the partial quotient,
$u$ its current place, and $R$ the signed remainder. Then $x=dQ+uR$,
with $u=r^{1-j}$ after $j$ digits in radix $r$. For square root the
corresponding identity is $x=Q^2+uR$, with $u=r^{-j}$. Storing the
place makes either identity executable with rational arithmetic.

For example, three radix-4 root steps with digits $-1,0,0$ on $9/16$
give $Q=3/4$ and zero remainder. The digit interval theorem explains
how to justify a selector independently of the number of steps.

## Reading one cycle

The state holds the values a digit-recurrence circuit carries from one
cycle to the next. With radix $r=2^b$, the next digit place is $u'=u/r$.
The circuit adds the selected signed digit $k$ at that place, giving
$Q'=Q+ku'$. Radix 4 advances by two binary places per cycle and radix 8
by three. A negative digit corrects an earlier partial result downwards.

For division, `divInit` starts with $Q=0$, $u=r$, and $R=x/r$. Each
cycle shifts $R$ by multiplying by $r$, selects a multiple $kd$ of the
divisor, and subtracts it. The identity
$d(Q+ku')+u'(rR-kd)=dQ+uR$ explains why the new state still represents
the same dividend. For square root, `rootInit` starts with a trial
value of one. Changing the partial root by $ku'$ changes its square by
$u'k(2Q+ku')$, so the correction to the shifted residual depends on $Q$
as well as $k$.

Russinoff §§10.1 and 10.4, Lemmas 10.1 and 10.9, give these two updates.
Read `divStep` and `rootStep` for the datapaths, then
`divRun_represents` and `rootRun_represents` for their exact decoding
invariants. Each decoding theorem accepts an arbitrary digit stream.
Accuracy requires an additional contract on the choices
(`DivAdmissible` or `RootAdmissible`), which the table proofs supply.

Wikipedia’s discussion of SRT division illustrates why signed digits
permit more than one safe choice. Russinoff’s article develops table
admissibility for a maximally redundant design. The tables in this
chapter use minimally redundant digit sets.
[Division algorithm](https://en.wikipedia.org/wiki/Division_algorithm#SRT_division) ·
[Computation and Formal Verification of SRT Quotient and Square Root Digit Selection Tables](https://doi.org/10.1109/TC.2012.40) ·
[Open paper](https://www.russinoff.com/papers/srt8.pdf)
-/

namespace FormalArithmetic.SRT

/-- **Source:** Chapter 10, §§10.1 and 10.4.
**Definition:** Approximation, current digit place and scaled residual.
**Rationale:** The same three coordinates suffice to decode either recurrence.
**Formalization:** All coordinates are exact rationals, including the signed residual. -/
structure State where
  value : Rat
  place : Rat
  remainder : Rat
deriving DecidableEq, Repr

/-- **Source:** Eq. (10.4), starting with a zero partial quotient.
**Definition:** Start with zero quotient, place equal to the radix, and remainder equal to the dividend divided by the radix.
**Rationale:** The initial state must already decode to the dividend.
**Formalization:** The representation theorem assumes the radix is nonzero. -/
def divInit (x r : Rat) : State := ⟨0, r, x / r⟩

/-- **Source:** Eqs. (10.3)–(10.4), Lemma 10.1.
**Definition:** Append the chosen quotient digit and subtract its divisor multiple.
**Rationale:** Subtracting the digit multiple compensates for the new quotient digit.
**Formalization:** Store the contracted place to account for the next radix shift. -/
def divStep (r d : Rat) (s : State) (k : Int) : State :=
  let u := s.place / r
  ⟨s.value + u * k, u, r * s.remainder - k * d⟩

/-- **Source:** Eqs. (10.15)–(10.16), starting with partial root one.
**Definition:** Start the approximation at one with unit place and remainder equal to the radicand minus one.
**Rationale:** One is the initial partial root on the normalized radicand interval.
**Formalization:** The initializer uses exact rational subtraction. -/
def rootInit (x : Rat) : State := ⟨1, 1, x - 1⟩

/-- **Source:** Lemma 10.9.
**Definition:** Append a signed root digit and update the scaled square residual.
**Rationale:** Expanding the square of the new partial root determines the subtracted multiple.
**Formalization:** Compute the next place once and share it between the root and residual. -/
def rootStep (r : Rat) (s : State) (k : Int) : State :=
  let u := s.place / r
  ⟨s.value + u * k, u, r * s.remainder - k * (2 * s.value + u * k)⟩

/-- **Source:** Chapter 10, iteration indexed by the number of selected digits.
**Definition:** Feed each intermediate state and its iteration index to the selector.
**Rationale:** The index permits distinct selector rows on the first iterations.
**Formalization:** Structural recursion on the number of steps guarantees termination. -/
def run (step : State → Int → State) (select : Nat → State → Int)
    (initial : State) : Nat → State
  | 0 => initial
  | j + 1 =>
    let s := run step select initial j
    step s (select j s)

/-- **Source:** Lemma 10.1.
**Statement:** One division step preserves the exact dividend represented by the state.
**Proof:** Expand the update and cancel the quotient-place division by the nonzero radix.
**Formalization:** Normalize the rational polynomial identity using the standard arithmetic solver. -/
theorem divStep_represents (r d : Rat) (hr : r ≠ 0) (s : State) (k : Int) :
    let t := divStep r d s k
    d * t.value + t.place * t.remainder = d * s.value + s.place * s.remainder := by
  have h := Rat.div_mul_cancel (a := s.place) hr
  dsimp [divStep]
  grind

/-- **Source:** Lemma 10.9.
**Statement:** One root step preserves the value of the radicand.
**Proof:** Expand the square and cancel the two cross terms with the residual correction.
**Formalization:** Use the nonzero radix to justify the place cancellation. -/
theorem rootStep_represents (r : Rat) (hr : r ≠ 0) (s : State) (k : Int) :
    let t := rootStep r s k
    t.value ^ 2 + t.place * t.remainder = s.value ^ 2 + s.place * s.remainder := by
  have h := Rat.div_mul_cancel (a := s.place) hr
  dsimp [rootStep]
  grind

/-- **Source:** Eqs. (10.3)–(10.4).
**Statement:** After any number of iterations, decoding the state gives the original dividend.
**Proof:** Induct on the step count using preservation at each step.
**Formalization:** The digit selector may vary by iteration and may inspect the whole state. -/
theorem divRun_represents (x r d : Rat) (hr : r ≠ 0) (sel : Nat → State → Int) (j : Nat) :
    let s := run (divStep r d) sel (divInit x r) j
    d * s.value + s.place * s.remainder = x := by
  induction j with
  | zero =>
    have h := Rat.div_mul_cancel (a := x) hr
    dsimp [run, divInit]
    grind
  | succ j ih =>
    simp only [run]
    rw [divStep_represents r d hr]
    exact ih

/-- **Source:** Eq. (10.16).
**Statement:** The root iterator represents the original radicand for every selected digit stream.
**Proof:** Induct on the step count, applying the one-step decoding equation.
**Formalization:** The decoding identity holds before imposing accuracy conditions on the digits. -/
theorem rootRun_represents (x r : Rat) (hr : r ≠ 0) (sel : Nat → State → Int) (j : Nat) :
    let s := run (rootStep r) sel (rootInit x) j
    s.value ^ 2 + s.place * s.remainder = x := by
  induction j with
  | zero => dsimp [run, rootInit]; grind
  | succ j ih =>
    simp only [run]
    rw [rootStep_represents r hr]
    exact ih

/-- **Source:** Lemma 10.3. The shifted remainder lies in the selected digit's interval.
**Definition:** The shifted division residual lies between the lower and upper thresholds for the chosen digit.
**Rationale:** Subtracting the divisor multiple translates these limits to the allowable residual range.
**Formalization:** Express both endpoints as rational products. -/
def DivAdmissible (r d ρ : Rat) (s : State) (k : Int) : Prop :=
  (k - ρ) * d ≤ r * s.remainder ∧ r * s.remainder ≤ (k + ρ) * d

/-- **Source:** Lemma 10.3.
**Statement:** An admissible division digit leaves the next residual between ±ρd.
**Proof:** Subtract the same digit multiple from both interval endpoints.
**Formalization:** Express the absolute bound as two inequalities. -/
theorem divStep_bound (r d ρ : Rat) (s : State) (k : Int)
    (h : DivAdmissible r d ρ s k) :
    -(ρ * d) ≤ (divStep r d s k).remainder ∧ (divStep r d s k).remainder ≤ ρ * d := by
  dsimp [DivAdmissible] at h
  dsimp [divStep]
  grind

/-- **Source:** Eq.
**Definition:** (10.17). Express the two root residual bounds in rational arithmetic.
**Rationale:** The cross term of the perturbed square gives the symmetric term, and squaring the perturbation gives the common offset.
**Formalization:** Store the lower and upper inequalities as a conjunction. -/
def RootBound (ρ : Rat) (s : State) : Prop :=
  -(2 * ρ * s.value) + ρ ^ 2 * s.place ≤ s.remainder ∧
  s.remainder ≤ 2 * ρ * s.value + ρ ^ 2 * s.place

/-- **Source:** §10.4, Lemma 10.12.
**Definition:** The two selection bounds for a root digit.
**Rationale:** Compare the shifted current residual with both possible endpoint corrections.
**Formalization:** Use the next place for the quadratic terms. -/
def RootAdmissible (r ρ : Rat) (s : State) (k : Int) : Prop :=
  2 * (k - ρ) * s.value + (k - ρ) ^ 2 * (s.place / r) ≤ r * s.remainder ∧
  r * s.remainder ≤ 2 * (k + ρ) * s.value + (k + ρ) ^ 2 * (s.place / r)

/-- **Source:** Lemma 10.12.
**Statement:** Any admissible root digit maintains both bounds on the scaled residual.
**Proof:** Expand the squares in the digit interval and subtract the recurrence correction.
**Formalization:** Rational ring normalization exposes the next-state bounds. -/
theorem rootStep_bound (r ρ : Rat) (s : State) (k : Int)
    (h : RootAdmissible r ρ s k) : RootBound ρ (rootStep r s k) := by
  dsimp [RootAdmissible] at h
  dsimp [RootBound, rootStep]
  grind

/-- **Source:** Lemma 10.10.
**Statement:** The root residual invariant encloses the radicand between two rational squares.
**Proof:** Multiply the residual inequalities by the nonnegative place, then expand both squares.
**Formalization:** The exact decoding equality supplies the radicand without a real square-root operator. -/
theorem root_squared_bounds (x ρ : Rat) (s : State)
    (hx : s.value ^ 2 + s.place * s.remainder = x) (hu : 0 ≤ s.place)
    (h : RootBound ρ s) :
    (s.value - ρ * s.place) ^ 2 ≤ x ∧ x ≤ (s.value + ρ * s.place) ^ 2 := by
  have lo := Rat.mul_le_mul_of_nonneg_left h.1 hu
  have hi := Rat.mul_le_mul_of_nonneg_left h.2 hu
  grind

end FormalArithmetic.SRT
