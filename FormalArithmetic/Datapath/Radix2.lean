import FormalArithmetic.SRT.Division
import FormalArithmetic.Add.CarrySave
import FormalArithmetic.Model.DigitSchedule
import FormalArithmetic.Model.Language
import FormalArithmetic.Datapath.Radix8

set_option autoImplicit false

/-!
# Three radix-2 division digits per clock

How much of a remainder must a divider inspect before choosing the next
quotient digit? In this design it is enough to inspect three high bits
from each of two rows. The price of the small selector is that one decision
advances just one binary place. Grouping three decisions inside a clock
delivers three places at each register boundary. Chapter 18 reaches six
places with two larger radix-8 decisions. These counts describe the
modeled schedules. Comparing their elapsed time would also require the
delay through each selector and update.

Russinoff Chapter 21 uses the same three signed digits $k\in\{-1,0,1\}$
for double, single, and half precision.
The initial digit is $1$, giving a remainder $x-d$ for the normalized
significands $x$ and $d$. The iterative phase executes three decisions
per clock. Clock observation zero in this section is the end of setup,
so observations 0, 1, and 2 expose digit states 1, 4, and 7.

The selector reads the three most significant bits of each signed
carry-save remainder row. Adding those signed prefixes gives an integer
$B$ representing twice the estimated remainder. If the two signed
rows sum to $2^{55}R$, their omitted low bits give $B\le 2R<B+2$.
The digit is positive when $B\ge0$, zero when $B=-1$, and negative
when $B\le-2$. The intended range is $-d\le R<d$ with $1\le d$.
The theorem `FormalArithmetic.Datapath.Radix2.selector_residual_bound`
proves these choices for the lowered word-level selector.

For example, normalized significands $x=1$ and $d=3/2$ give
$Q=1$ and $R=-1/2$ after setup. Using the exact remainder to form
the estimate, the next three digits are $0,-1,0$. Their places
are $1/2,1/4,1/8$, giving $Q=3/4$ and $R=-1$ at the first
iterative clock boundary. Each edge preserves $x=dQ+uR$, with
$u=2^{1-j}$ after $j$ digits. The theorem
`FormalArithmetic.Datapath.Radix2.observed_error` turns this decoding
identity and the residual bound into an error bracket for $x/d$.

For a geometric view of that bracket, Atkins plots the intervals of
partial remainders for which each quotient digit is admissible. Overlap
gives a selector room to operate with truncated inputs.
[The Theory and Implementation of SRT Division](https://doi.org/10.2172/4561774)
([open report](https://www.osti.gov/servlets/purl/4561774)).
-/

namespace FormalArithmetic.Datapath.Radix2

open FormalArithmetic.SRT
open FormalArithmetic.Model
open FormalArithmetic.Model.DigitSchedule

/-- **Source:** Russinoff §21.1, Eq. (21.4).
**Definition:** Sum the signed three-bit heads of the two 57-bit rows.
**Rationale:** One shared estimate drives all three digit choices.
**Formalization:** Sign-decode each extracted word before adding. -/
def headSum (s c : BitVec 57) : Int :=
  (s.extractLsb' 54 3).toInt + (c.extractLsb' 54 3).toInt

private theorem headValue (word : BitVec 57) :
    (word.extractLsb' 54 3).toInt = word.toInt / (2^54 : Int) := by
  rw [BitVec.toInt_extractLsb', Nat.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_bmod]
  have h := word.isLt
  simp only [Int.bmod_def]
  simp only [Nat.reducePow] at *
  split <;> split <;> omega

/-- **Source:** Russinoff §21.1, Lemma 21.1.
**Statement:** A pair of exactly decoded signed rows gives a one-unit estimate error.
**Proof:** Signed head extraction divides by the weight of the low field and rounds
down. Each row contributes less than one discarded field to the error.
**Formalization:** Use the integer sum of the rows for $2^{55}R$. -/
theorem headSum_bounds (s c : BitVec 57) :
    headSum s c * (2^54 : Int) ≤ s.toInt + c.toInt ∧
      s.toInt + c.toInt < (headSum s c + 2) * (2^54 : Int) := by
  unfold headSum
  rw [headValue, headValue]
  omega

/-- **Source:** Russinoff §21.3, Lemma 21.6.
**Definition:** Select the next digit from twice the estimated remainder.
**Rationale:** Two comparisons partition the integer estimates into three classes.
**Formalization:** Return a signed integer digit with values $-1$, $0$, or $1$. -/
def choose (estimate : Int) : Int :=
  if 0 ≤ estimate then 1 else if estimate = -1 then 0 else -1

/-- **Source:** Russinoff §21.3, Lemma 21.6.
**Statement:** The selector returns one of the three radix-2 digits.
**Proof:** Split on the two comparisons.
**Formalization:** State both bounds on the signed integer. -/
theorem choose_range (estimate : Int) : -1 ≤ choose estimate ∧ choose estimate ≤ 1 := by
  unfold choose
  split <;> first | omega | split <;> omega

/-- **Source:** Russinoff §21.3, Lemma 21.7.
**Statement:** An accurate estimate selects a digit that preserves the half-open residual range.
**Proof:** Split on the selector. The middle case uses $d\ge1$ and
$-1\le 2R<1$. The positive and negative cases use the sign of $2R$.
**Formalization:** The numerator and divisor are exact rationals. -/
theorem choose_bound (d r : Rat) (estimate : Int) (hd : 1 ≤ d)
    (lo : -d ≤ r) (hi : r < d)
    (estLo : (estimate : Rat) ≤ 2*r) (estHi : 2*r < (estimate : Rat) + 2) :
    let next := 2*r - (choose estimate : Rat)*d;
    -d ≤ next ∧ next < d := by
  simp only [choose]
  split
  · have h : (0 : Rat) ≤ (estimate : Rat) := by exact_mod_cast ‹0 ≤ estimate›
    change -d ≤ 2*r - 1*d ∧ 2*r - 1*d < d
    grind
  · rename_i hneg
    split
    · subst estimate
      change (-1 : Rat) ≤ 2*r at estLo
      change 2*r < (-1 : Rat) + 2 at estHi
      change -d ≤ 2*r - 0*d ∧ 2*r - 0*d < d
      grind
    · have he : estimate ≤ -2 := by omega
      have h : (estimate : Rat) ≤ ((-2 : Int) : Rat) := Rat.intCast_le_intCast.mpr he
      change (estimate : Rat) ≤ (-2 : Rat) at h
      change -d ≤ 2*r - (-1)*d ∧ 2*r - (-1)*d < d
      grind

/-- **Source:** Russinoff §21.3, Lemma 21.6.
**Definition:** A word-level expression for the selector, with two signed row inputs.
**Rationale:** Four bits suffice for the sum of two signed three-bit heads.
**Formalization:** Bind the sign-extended sum once and use it in both conditions. -/
def selector : Expr [.word 57, .word 57] (.word 2) :=
  let head (r : Ref [.word 57, .word 57] (.word 57)) : Expr [.word 57, .word 57] (.word 4) :=
    .unary (.signExtend 4) (.unary (.slice 54 3) (.var r))
  let estimate : Expr [.word 4, .word 57, .word 57] (.word 4) := .var .here
  .letE (.binary .add (head .here) (head (.there .here)))
    (.mux (.binary .slt estimate (.lit 0))
      (.mux (.binary .eq estimate (.lit (-1))) (.lit 0) (.lit (-1)))
      (.lit 1))

private theorem headWord_exact (a b : BitVec 3) :
    (a.signExtend 4 + b.signExtend 4).toInt = a.toInt + b.toInt := by
  have la := BitVec.le_toInt a
  have ha := BitVec.toInt_lt (x := a)
  have lb := BitVec.le_toInt b
  have hb := BitVec.toInt_lt (x := b)
  rw [BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by decide),
    BitVec.toInt_signExtend_of_le (by decide), Int.bmod_eq_of_le] <;> omega

private theorem wordChoice (estimate : BitVec 4) :
    (if estimate.slt 0 then if estimate == -1 then 0 else -1 else 1 : BitVec 2).toInt =
      choose estimate.toInt := by
  unfold choose
  by_cases neg : estimate.toInt < 0
  · have cmp : estimate.slt 0 = true := BitVec.slt_iff_toInt_lt.mpr neg
    have nonpos : ¬ 0 ≤ estimate.toInt := by omega
    rw [cmp, ite_eq_right nonpos]
    by_cases minusOne : estimate.toInt = -1
    · have h : estimate = -1 := BitVec.toInt_inj.mp minusOne
      rw [ite_eq_left minusOne, h]
      decide
    · have h : estimate ≠ -1 := fun eq => minusOne (BitVec.toInt_inj.mpr eq)
      rw [ite_eq_right minusOne, beq_eq_false_iff_ne.mpr h]
      decide
  · have cmp : estimate.slt 0 = false := by
      by_cases cmp : estimate.slt 0 = true
      · exact False.elim (neg (BitVec.slt_iff_toInt_lt.mp cmp))
      · exact Bool.eq_false_iff.mpr cmp
    have nonneg : 0 ≤ estimate.toInt := by omega
    rw [cmp, ite_eq_left nonneg]
    rfl

/-- **Source:** Russinoff §21.3, Lemma 21.6.
**Statement:** The lowered selector produces exactly the mathematical digit for the two row heads.
**Proof:** The two signed three-bit terms fit in the four-bit sum, and each
word comparison agrees with its integer comparison.
**Formalization:** Decode the two-bit result as a signed number. -/
theorem selector_correct (s c : BitVec 57) :
    (selector.lower.eval (Env.push s (Env.push c Env.empty))).toInt = choose (headSum s c) := by
  rw [Expr.lower_correct]
  change (if (s.extractLsb' 54 3 |>.signExtend 4) +
      (c.extractLsb' 54 3 |>.signExtend 4) |>.slt 0 then
        if (s.extractLsb' 54 3 |>.signExtend 4) +
          (c.extractLsb' 54 3 |>.signExtend 4) == -1 then 0 else -1
      else 1 : BitVec 2).toInt = _
  rw [wordChoice, headWord_exact]
  rfl

/-- **Source:** Russinoff §21.3, Lemma 21.7.
**Statement:** The lowered selector preserves the residual interval in exact scaled integer units.
**Proof:** Use the head error bound and split on the three digit cases.
**Formalization:** The input residual is the signed sum of the supplied 57-bit rows.
The divisor uses the same fixed scale, $2^{55}$. -/
theorem selector_residual_bound (s c : BitVec 57) (d : Int) (hd : 2^55 ≤ d)
    (lo : -d ≤ s.toInt + c.toInt) (hi : s.toInt + c.toInt < d) :
    let digit := (selector.lower.eval (Env.push s (Env.push c Env.empty))).toInt
    let r := 2*(s.toInt + c.toInt) - digit*d;
    -d ≤ r ∧ r < d := by
  have h := headSum_bounds s c
  rw [selector_correct]
  unfold choose
  split
  · grind
  · split <;> grind

/-- **Source:** Russinoff §21.3, Lemma 21.5.
**Definition:** Append a radix-2 digit to the quotient and its predecessor.
**Rationale:** A negative digit selects a borrowed prefix before appending a binary suffix.
The decremented quotient also borrows on a zero digit.
**Formalization:** Represent the growing quotient in integer units of the current place. -/
def appendDigit (q qm k : Int) : Int × Int :=
  ((if k < 0 then qm else q) * 2 + k % 2,
   (if k ≤ 0 then qm else q) * 2 + (k - 1) % 2)

/-- **Source:** Russinoff §21.3, Lemma 21.5.
**Statement:** Appending a valid digit updates the scaled quotient and preserves its predecessor.
**Proof:** Use the three possible digit values after substituting the old predecessor.
**Formalization:** The result holds at any digit index, before storage at a fixed width. -/
theorem appendDigit_correct (q k : Int) (lo : -1 ≤ k) (hi : k ≤ 1) :
    appendDigit q (q - 1) k = (2*q + k, 2*q + k - 1) := by
  unfold appendDigit
  congr 1 <;> split <;> omega

/-- **Source:** Russinoff §21.3, Lemma 21.10 and the compressor of §8.1.
**Definition:** Compute the raw carry-save rows of a digit update at word width $w$.
**Rationale:** Compress the two shifted old rows and the selected signed divisor multiple.
**Formalization:** The stored carry row is shifted to account for its column weight. -/
def updateRows {w : Nat} (s c multiple : BitVec w) : BitVec w × BitVec w :=
  let pair := Add.compress3 (2*s) (2*c) multiple
  (pair.1, 2*pair.2)

/-- **Source:** Russinoff §21.3, Lemma 21.10.
**Statement:** The raw row update implements the remainder recurrence modulo the word width.
**Proof:** Take the compressor's weighted-sum theorem modulo $2^w$.
**Formalization:** The selected signed divisor correction is supplied as a word. -/
theorem updateRows_correct {w : Nat} (s c multiple : BitVec w) :
    let rows := updateRows s c multiple
    rows.1 + rows.2 = 2*(s+c) + multiple := by
  have h := congrArg (BitVec.ofNat w) (Add.compress3_correct (2*s) (2*c) multiple)
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat] at h
  have two : BitVec.ofNat w 2 = (2 : BitVec w) := rfl
  rw [two] at h
  simpa only [updateRows, BitVec.setWidth_eq, BitVec.mul_add] using h.symm

/-!
## Boundaries and lane independence

The scheduler below describes the three signed digit updates on exact
recurrence state. The built-in reference estimator computes the floor of
$2R$. The proof of the digit bound accepts any estimate satisfying the
stated interval, including the estimate from the two word heads when the
signed row sum is exact. The raw compressor theorem establishes modular
row equality. The sign-bit repair of §21.3 has the separate obligation
to preserve equality as a sum of two signed integers.

For single precision, the RTL evaluates the recurrence in two independent
lanes. For half precision it uses four. Each lane has a distinct pair of
significands and an independent partial quotient. The theorem
`FormalArithmetic.Datapath.Radix2.observedLanes_eq` identifies each
projected result with a scalar run. Packed operand
extraction, per-format rounding and exception flag combination are
specific to the surrounding divider.
-/

/-- **Source:** Russinoff §§21.2–21.3, Eqs. (10.3) and (10.4).
**Definition:** Initialize the iterative phase using the prescribed digit $1$.
**Rationale:** The initial quotient is one and the initial post-setup remainder is $x-d$.
**Formalization:** Reuse the Chapter 10 radix-2 update. -/
def setup (x d : Rat) : State :=
  divStep 2 d (divInit x 2) 1

/-- **Source:** Russinoff §21.2, Lemma 21.3(a), and §10.1, Lemma 10.1.
**Statement:** Setup produces an in-range remainder and represents the dividend exactly.
**Proof:** The first remainder is $x-d$. Use the normalized domain and the
Chapter 10 decoding equation at the initial update.
**Formalization:** The bounds require $0<x<2d$. -/
theorem setup_correct (x d : Rat) (xl : 0 < x) (xh : x < 2*d) :
    let s := setup x d;
    -d ≤ s.remainder ∧ s.remainder < d ∧ d*s.value + s.place*s.remainder = x := by
  have decode := divRun_represents x 2 d (by decide) (fun _ _ => 1) 1
  have cancel := Rat.div_mul_cancel (a := x) (b := 2) (by decide)
  change -d ≤ (setup x d).remainder ∧ (setup x d).remainder < d ∧ _
  refine ⟨?_, ?_, decode⟩
  all_goals dsimp [setup, divStep, divInit]; grind

/-- **Source:** Russinoff §21.3, using the selector formula of Lemma 21.6.
**Definition:** Run one digit with the reference estimate given by the floor of twice the residual.
**Rationale:** The reference estimate satisfies the same interval as the hardware estimate.
**Formalization:** Reuse the exact rational division recurrence. -/
def referenceDigit (d : Rat) (s : State) : State :=
  divStep 2 d s (choose (2*s.remainder).floor)

/-- **Source:** Russinoff §21.3, Lemma 21.7.
**Statement:** A reference digit preserves the residual interval and dividend decoding.
**Proof:** The floor inequalities discharge the estimate assumptions.
Apply recurrence correctness for preservation of decoding.
**Formalization:** The invariant is a conjunction on the exact recurrence coordinates. -/
theorem referenceDigit_preserves (d x : Rat) (hd : 1 ≤ d) (s : State)
    (h : -d ≤ s.remainder ∧ s.remainder < d ∧ d*s.value + s.place*s.remainder = x) :
    let t := referenceDigit d s;
    -d ≤ t.remainder ∧ t.remainder < d ∧ d*t.value + t.place*t.remainder = x := by
  have lo := Rat.floor_le (2*s.remainder)
  have hi : 2*s.remainder < ((2*s.remainder).floor : Rat) + 2 := by
    have hh := Rat.lt_floor_add_one (2*s.remainder)
    push_cast at hh
    grind
  have bounds := choose_bound d s.remainder _ hd h.1 h.2.1 lo hi
  refine ⟨bounds.1, bounds.2, ?_⟩
  unfold referenceDigit
  rw [divStep_represents 2 d (by decide)]
  exact h.2.2

/-- **Source:** Russinoff §§21.1–21.3.
**Definition:** Observe the normalized scalar reference after a number of three-digit clocks.
**Rationale:** The initial decision is done during setup, before this clock count begins.
**Formalization:** Use the same three-step schedule at every iterative clock. -/
def observed (x d : Rat) (clock : Nat) : State :=
  clockRun (fun _ => referenceDigit d) (fun _ => 3) (setup x d) clock

private theorem threeDigits (clock : Nat) : digitsBefore (fun _ => 3) clock = 3*clock := by
  induction clock with
  | zero => rfl
  | succ clock ih => simp only [digitsBefore, ih]; omega

/-- **Source:** Russinoff §21.1.
**Statement:** After clock $c$, the observed state agrees with the initial decision
followed by $3c$ ordinary digit updates.
**Proof:** Apply schedule refinement and count the completed iterations.
**Formalization:** Every clock uses one sequence of three dependent digit transformations. -/
theorem observed_eq (x d : Rat) (clock : Nat) :
    observed x d clock = digitRun (fun _ => referenceDigit d) (setup x d) (3*clock) := by
  unfold observed
  rw [clockRun_eq_digitRun, threeDigits]

/-- **Source:** Russinoff §§21.1–21.3, Lemmas 21.3 and 21.7.
**Statement:** The residual interval and decoding equation hold at each iterative clock.
**Proof:** The setup handles the first digit. The residual and decoding properties then
follow from each ordinary digit, so they also hold for every three-digit group.
**Formalization:** Observations are indexed by completed iterative clocks. -/
theorem observed_correct (x d : Rat) (hd : 1 ≤ d) (xl : 0 < x) (xh : x < 2*d) (clock : Nat) :
    let s := observed x d clock;
    -d ≤ s.remainder ∧ s.remainder < d ∧ d*s.value + s.place*s.remainder = x :=
  clockRun_invariant (fun _ => referenceDigit d) (fun _ => 3) (setup x d)
    (fun _ s => -d ≤ s.remainder ∧ s.remainder < d ∧ d*s.value + s.place*s.remainder = x)
    (setup_correct x d xl xh) (fun _ s h => referenceDigit_preserves d x hd s h) clock

private theorem digit_place (x d : Rat) (j : Nat) :
    (digitRun (fun _ => referenceDigit d) (setup x d) j).place = (1/2 : Rat)^j := by
  induction j with
  | zero =>
    change (2 : Rat)/2 = (1/2 : Rat)^0
    decide +kernel
  | succ j ih =>
    change (digitRun (fun _ => referenceDigit d) (setup x d) j).place / 2 = (1/2 : Rat)^(j+1)
    have eq : ((2 : Rat)⁻¹) = 1/2 := by decide +kernel
    rw [ih, Rat.pow_succ, Rat.div_def, eq]

/-- **Source:** Russinoff §21.1, Eq. (10.3).
**Statement:** Each radix-2 digit halves the quotient place, so three digits divide it by eight.
**Proof:** The first digit uses the unit place. Induct on each subsequent digit,
then substitute the number of digits in a clock.
**Formalization:** The place is expressed as a rational power of one half. -/
theorem observed_place (x d : Rat) (clock : Nat) :
    (observed x d clock).place = (1/2 : Rat)^(3*clock) := by
  rw [observed_eq, digit_place]

/-- **Source:** Russinoff §21.1 and Eq. (10.7).
**Statement:** At every iterative clock the partial quotient differs from $x/d$ by at most one
current digit place.
**Proof:** Combine the residual bound, exact decoding, and place value with the
Chapter 10 quotient-error lemma.
**Formalization:** Both endpoints use exact rationals. -/
theorem observed_error (x d : Rat) (hd : 1 ≤ d) (xl : 0 < x) (xh : x < 2*d) (clock : Nat) :
    let q := (observed x d clock).value
    let u := (1/2 : Rat)^(3*clock);
    q-u ≤ x/d ∧ x/d ≤ q+u := by
  have h := observed_correct x d hd xl xh clock
  have place := observed_place x d clock
  have pos : 0 ≤ (observed x d clock).place := by
    rw [place]
    exact Rat.pow_nonneg (by decide +kernel)
  have error := quotient_error x d 1 (observed x d clock) (by grind) pos h.2.2
    (by simpa only [Rat.one_mul] using And.intro h.1 (Rat.le_of_lt h.2.1))
  simpa only [Rat.one_mul, place] using error

/-- **Source:** Russinoff §§21.2–21.3, example of the three-digit clock.
**Statement:** Starting from $x=1$ and $d=3/2$, the first grouped observation
has partial quotient $3/4$ and remainder $-1$.
**Proof:** Evaluate setup and then the three ordinary digits.
**Formalization:** This tests the rational reference values independently of the general bounds. -/
theorem first_group_example :
    (observed 1 (3/2) 1).value = 3/4 ∧ (observed 1 (3/2) 1).remainder = -1 := by
  decide +kernel

/-!
## Truncation and sticky

At the last digit boundary, let $q$ be the integer quotient prefix in
units of the current place. The exact quotient in those units is
$q + R/d$, where $-1 \le R/d < 1$. A negative remainder decrements
the prefix to get the floor. When $R=0$, the prefix is itself exact.
When $R=-d$, the decremented prefix is exact too. This endpoint is
specific to the maximally redundant radix-2 residual interval and
matters for the sticky bit. Both cases are included in
`FormalArithmetic.Datapath.Radix2.truncated_spec`.
-/

/-- **Source:** Russinoff §21.3, Lemma 21.5.
**Definition:** Compute the integer quotient prefix at a digit boundary after setup.
**Rationale:** Appending a digit doubles the old prefix and adds the new signed digit.
**Formalization:** Count only the digits after the initial quotient prefix of one. -/
def coefficient (x d : Rat) : Nat → Int
  | 0 => 1
  | j+1 =>
    let s := digitRun (fun _ => referenceDigit d) (setup x d) j
    2 * coefficient x d j + choose (2*s.remainder).floor

/-- **Source:** Russinoff §21.3, Lemma 21.5.
**Statement:** The prefix times the current place equals the partial quotient.
**Proof:** Each place halves while the prefix doubles and appends the signed digit.
**Formalization:** This describes the scalar driver's exact prefix before fixed-width encoding. -/
theorem coefficient_value (x d : Rat) (j : Nat) :
    let s := digitRun (fun _ => referenceDigit d) (setup x d) j
    s.value = s.place * (coefficient x d j : Rat) := by
  induction j with
  | zero =>
    change (0 : Rat) + 2/2 * (1 : Rat) = 2/2 * (1 : Rat)
    grind
  | succ j ih =>
    let s := digitRun (fun _ => referenceDigit d) (setup x d) j
    let k := choose (2*s.remainder).floor
    change s.value + s.place/2*(k : Rat) = s.place/2 * ((2*coefficient x d j+k : Int) : Rat)
    change s.value = s.place * _ at ih
    have eq := Rat.div_mul_cancel (a := s.place) (b := 2) (by decide)
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat]
    grind

/-- **Source:** Russinoff §21.4, Lemmas 21.16 and 21.17.
**Definition:** Correct the quotient prefix by the remainder sign and return its exactness.
**Rationale:** A negative remainder selects the predecessor. It can be exactly one
place below the uncorrected quotient when the remainder equals the negated divisor.
**Formalization:** The second component is true when the sticky bit is clear. -/
def truncated (x d : Rat) (clock : Nat) : Int × Bool :=
  let r := (observed x d clock).remainder
  let q := coefficient x d (3*clock)
  (if r < 0 then q-1 else q, decide (r=0 ∨ r = -d))

/-- **Source:** Russinoff §21.4, the quotient grid in Lemma 21.17.
**Statement:** An error in $[-1,1)$ decrements the integer floor exactly when it is
negative, with grid exactness at the errors $-1$ and $0$.
**Proof:** Classify the floor of the error and add the integer prefix.
**Formalization:** The auxiliary grid lemma also applies to the finite-word circuit. -/
theorem floorAdjust_spec (q : Int) (e : Rat) (lo : -1 ≤ e) (hi : e < 1) :
    ((q : Rat)+e).floor = (if e < 0 then q-1 else q) ∧
    (((q : Rat)+e) = (((q : Rat)+e).floor : Rat) ↔ e=0 ∨ e = -1) := by
  have ef : e.floor = if e < 0 then -1 else 0 := by
    split
    · apply Int.le_antisymm
      · have : e.floor < (0 : Int) := Rat.floor_lt_iff.mpr (by exact ‹e < 0›)
        omega
      · apply Rat.le_floor_iff.mpr
        exact lo
    · apply Int.le_antisymm
      · have : e.floor < (1 : Int) := Rat.floor_lt_iff.mpr hi
        omega
      · apply Rat.le_floor_iff.mpr
        grind
  rw [Rat.add_comm (q : Rat) e, Rat.floor_add_intCast, ef]
  split <;> simp only [Rat.intCast_add, Rat.intCast_neg, Rat.intCast_one, Rat.intCast_zero] <;> grind

/-- **Source:** Russinoff §21.4, Lemma 21.17.
**Statement:** The corrected prefix is the floor of the exact quotient on the current grid,
with exactness if and only if no remainder remains at that grid.
**Proof:** Decode the prefix and residual, then apply the floor adjustment on the
half-open residual interval including the lower endpoint.
**Formalization:** Dividing the exact quotient by the current place expresses it in grid units. -/
theorem truncated_spec (x d : Rat) (hd : 1 ≤ d) (xl : 0 < x) (xh : x < 2*d) (clock : Nat) :
    let z := x/d/(observed x d clock).place
    truncated x d clock = (z.floor, decide (z = (z.floor : Rat))) := by
  let s := observed x d clock
  let q := coefficient x d (3*clock)
  have dpos : 0 < d := by grind
  have spos : 0 < s.place := by
    change 0 < (observed x d clock).place
    rw [observed_place]
    exact Rat.pow_pos (by decide +kernel)
  have ⟨lo, hi, rep⟩ := observed_correct x d hd xl xh clock
  have hq : s.value = s.place * (q : Rat) := by
    simp only [s, observed_eq]
    exact coefficient_value x d _
  have lo' : -1 ≤ s.remainder/d := by
    apply Rat.not_lt.mp
    intro h
    have h' := (Rat.div_lt_iff dpos).mp h
    change -d ≤ s.remainder at lo
    grind
  have hi' : s.remainder/d < 1 := (Rat.div_lt_iff dpos).mpr (by grind)
  have decoded : x/d/s.place = (q : Rat)+s.remainder/d := by
    have c1 := Rat.div_mul_cancel (a := x/d) (b := s.place) (by grind)
    have c2 := Rat.div_mul_cancel (a := x) (b := d) (by grind)
    have c3 := Rat.div_mul_cancel (a := s.remainder) (b := d) (by grind)
    change d*s.value + s.place*s.remainder = x at rep
    grind
  have sign : s.remainder/d < 0 ↔ s.remainder < 0 := by rw [Rat.div_lt_iff dpos]; simp
  have exactness : s.remainder/d = 0 ∨ s.remainder/d = -1 ↔
      s.remainder = 0 ∨ s.remainder = -d := by
    have cancel := Rat.div_mul_cancel (a := s.remainder) (b := d) (by grind)
    constructor <;> intro h <;> rcases h with h | h <;> grind
  have floor := floorAdjust_spec q (s.remainder/d) lo' hi'
  change (if s.remainder < 0 then q-1 else q, decide (s.remainder = 0 ∨ s.remainder = -d)) =
    ((x/d/s.place).floor, decide (x/d/s.place = (((x/d/s.place).floor : Int) : Rat)))
  rw [decoded]
  simp only [floor.2, exactness]
  simp only [floor.1, sign]

/-- **Source:** Russinoff §21.4, Lemma 21.17, example of its lower endpoint.
**Statement:** Equal normalized operands $x=d=3/2$ reach a remainder of $-d$ at the
first clock, and the decremented prefix is exactly eight at place $1/8$.
**Proof:** Evaluate the reference digits, residual, and truncation.
**Formalization:** Sticky is clear despite the nonzero remainder. -/
theorem truncated_endpoint_example :
    (observed (3/2) (3/2) 1).remainder = -(3/2) ∧ truncated (3/2) (3/2) 1 = (8, true) := by
  decide +kernel

private theorem grid_units (x d : Rat) (clock : Nat) :
    (observed x d clock).place * 2^(3*clock) = 1 := by
  have eq : (1/2 : Rat)*2 = 1 := by decide +kernel
  rw [observed_place]
  generalize 3*clock = n
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    simp only [Rat.pow_succ]
    grind

/-- **Source:** Russinoff §21.4, guard and sticky from the shifted truncated quotient.
**Definition:** Retain the prescribed number of fractional quotient bits and combine low
discarded digits with the residual exactness.
**Rationale:** Single precision generates more digits than are needed for its guard bit.
**Formalization:** Reuse the format-independent coarsening circuit from Chapter 18. -/
def quotientBits (x d : Rat) (clock places : Nat) : Int × Bool :=
  Radix8.coarsen (truncated x d clock) (3*clock-places)

/-- **Source:** Russinoff §21.4, Lemmas 21.17 and 21.18.
**Statement:** With enough computed digits, the retained prefix is the exact truncation,
and its sticky bit identifies whether any exact quotient value was discarded.
**Proof:** Combine the exact fine-grid result with the coarsening theorem, then rewrite
the grid using the number of completed digits.
**Formalization:** Any precision represented by the completed clock count is supported. -/
theorem quotientBits_correct (x d : Rat) (hd : 1 ≤ d) (xl : 0 < x) (xh : x < 2*d)
    (clock places : Nat) (enough : places ≤ 3*clock) :
    let z := 2^places*(x/d)
    quotientBits x d clock places = (z.floor, decide (z=(z.floor : Rat))) := by
  let u := (observed x d clock).place
  have unit : u*2^(3*clock) = 1 := grid_units x d clock
  have pos : 0 < (2 : Rat)^(3*clock-places) := Rat.pow_pos (by decide)
  have splitPow : (2 : Rat)^(3*clock) = 2^places*2^(3*clock-places) := by
    have h : (2 : Int)^(3*clock) = 2^places*2^(3*clock-places) := by
      rw [← Int.pow_add, show places+(3*clock-places)=3*clock by omega]
    simpa only [Rat.intCast_pow, Rat.intCast_mul, Rat.intCast_ofNat] using Rat.intCast_inj.mpr h
  have units : x/d/u/2^(3*clock-places) = 2^places*(x/d) := by
    have c1 := Rat.div_mul_cancel (a := x/d) (b := u) (by grind)
    have c2 := Rat.div_mul_cancel (a := x/d/u) (b := 2^(3*clock-places)) (by grind)
    grind
  unfold quotientBits
  rw [truncated_spec _ _ hd xl xh, Radix8.coarsen_spec]
  change ((x/d/u/2^(3*clock-places)).floor, _) = _
  rw [units]

open FormalArithmetic.Float

/-- **Source:** Russinoff §21.4, rounding after truncation and shifting.
**Definition:** Round a signed normalized quotient on a chosen binary grid.
**Rationale:** The lowest retained quotient bit is guard, with discarded digits and residual
encoded by sticky.
**Formalization:** Use the chosen number of clocks and $2^{1-p}$ output spacing for $p$ places. -/
def roundedQuotient (mode : RoundingMode) (negative : Bool) (x d : Rat)
    (clock places : Nat) : Rounded :=
  Radix8.roundGuarded mode negative (2/2^places) (quotientBits x d clock places)

/-- **Source:** Russinoff §21.4, rounding the final quotient significand.
**Statement:** Grid rounding and inexactness agree with rounding the exact signed quotient.
**Proof:** The coarsened quotients supply the guard-grid floor and exactness required by
the shared rounding theorem.
**Formalization:** All arithmetic rounding modes share the same proof at positive spacing. -/
theorem roundedQuotient_correct (mode : RoundingMode) (negative : Bool) (x d : Rat)
    (hd : 1 ≤ d) (xl : 0 < x) (xh : x < 2*d)
    (clock places : Nat) (enough : places ≤ 3*clock) :
    roundedQuotient mode negative x d clock places =
      roundGrid mode (2/2^places) (if negative then -(x/d) else x/d) := by
  have dp : 0 < d := by grind
  have magPos : 0 < x/d := (Rat.lt_div_iff dp).mpr (by grind)
  have pp : (0 : Rat) < 2^places := Rat.pow_pos (by decide)
  have sp : (0 : Rat) < 2/2^places := (Rat.lt_div_iff pp).mpr (by grind)
  have cancel := Rat.div_mul_cancel (a := (2 : Rat)) (b := 2^places) (by grind)
  have cancel' := Rat.div_mul_cancel (a := x/d) (b := (2/2^places : Rat)) (by grind)
  have eqn : 2*(x/d/(2/2^places)) = 2^places*(x/d) := by grind
  have h := Radix8.roundGuarded_correct mode negative (2/2^places) (x/d) sp magPos
  unfold roundedQuotient
  rw [quotientBits_correct _ _ hd xl xh _ _ enough]
  simpa only [eqn] using h

/-- **Source:** Russinoff §21.1, vector execution in independent lanes.
**Definition:** Execute a lane bank with one scalar state per element.
**Rationale:** Each digit group uses just the corresponding lane's divisor and registers.
**Formalization:** A finite index supports both two- and four-lane layouts. -/
def observedLanes {lanes : Nat} (x d : Fin lanes → Rat) : Nat → Fin lanes → State
  | 0, lane => setup (x lane) (d lane)
  | clock + 1, lane =>
    advance (fun _ => referenceDigit (d lane)) (3*clock) (observedLanes x d clock lane) 3

/-- **Source:** Russinoff §21.1, vector execution in independent lanes.
**Statement:** Every lane agrees with a scalar run on its own significands.
**Proof:** Induct by clock and rewrite the common digit count.
**Formalization:** A lane index selects the component equality at any clock. -/
theorem observedLanes_eq {lanes : Nat} (x d : Fin lanes → Rat) (clock : Nat) (lane : Fin lanes) :
    observedLanes x d clock lane = observed (x lane) (d lane) clock := by
  unfold observed
  induction clock with
  | zero => rfl
  | succ clock ih =>
    simp only [observedLanes, ih, clockRun, threeDigits]

/-!
## Packed words and sticky status

In a 64-bit vector, binary32 lane 0 occupies bits 31 through 0 and
lane 1 occupies bits 63 through 32. Binary16 divides the same word
into four consecutive 16-bit lanes. The wrappers here accept a
scalar lane operation on encoded words, route the two operands to each
lane, and pack the encoded results in the original positions.

Each lane supplies the exception bits it raises. Bitwise OR combines
these flags across lanes. A second OR merges those eight flag bits into
the incoming FPSCR. Its existing flags survive and its upper control
bits are preserved. For example, if one lane sets divide-by-zero and
another sets inexact, the returned cumulative status has both bits set.
The scalar arithmetic and final encoding can be checked separately at
the callback interface.
-/

/-- **Source:** Russinoff §21.1, single-precision vectors.
**Definition:** Extract the encoded binary32 word at a lane.
**Rationale:** Lane indices start at the least significant word.
**Formalization:** Each index selects 32 adjacent bits. -/
def extractSingle (word : BitVec 64) (lane : Fin 2) : BitVec 32 :=
  word.extractLsb' (32*lane.val) 32

/-- **Source:** Russinoff §21.1, half-precision vectors.
**Definition:** Extract the encoded binary16 word at a lane.
**Rationale:** Lane indices start at the least significant word.
**Formalization:** Each index selects 16 adjacent bits. -/
def extractHalf (word : BitVec 64) (lane : Fin 4) : BitVec 16 :=
  word.extractLsb' (16*lane.val) 16

/-- **Source:** Russinoff §21.1, single-precision vectors.
**Definition:** Place two binary32 words in a 64-bit result.
**Rationale:** Concatenating the high lane before the low lane matches the operand layout.
**Formalization:** The concatenated widths give exactly 64 bits. -/
def packSingle (lane : Fin 2 → BitVec 32) : BitVec 64 :=
  lane 1 ++ lane 0

/-- **Source:** Russinoff §21.1, half-precision vectors.
**Definition:** Place four binary16 words in a 64-bit result.
**Rationale:** From most to least significant, the lanes appear in descending index order.
**Formalization:** The concatenated widths give exactly 64 bits. -/
def packHalf (lane : Fin 4 → BitVec 16) : BitVec 64 :=
  lane 3 ++ lane 2 ++ lane 1 ++ lane 0

/-- **Source:** Russinoff §21.1, single-precision vectors.
**Statement:** Each binary32 slice selects its own result word.
**Proof:** Split the finite lane index and use the matching half of the concatenation.
**Formalization:** Both slices are compared as encoded 32-bit words. -/
theorem extractSingle_pack (words : Fin 2 → BitVec 32) (lane : Fin 2) :
    extractSingle (packSingle words) lane = words lane := by
  have cases : lane = 0 ∨ lane = 1 := by
    have bound := lane.isLt
    omega
  rcases cases with rfl | rfl
  · exact BitVec.extractLsb'_append_eq_right
  · exact BitVec.extractLsb'_append_eq_left

/-- **Source:** Russinoff §21.1, half-precision vectors.
**Statement:** Each binary16 slice selects its own result word.
**Proof:** Split the finite lane index and use the matching quarter of the concatenation.
**Formalization:** All four slices are compared as encoded 16-bit words. -/
theorem extractHalf_pack (words : Fin 4 → BitVec 16) (lane : Fin 4) :
    extractHalf (packHalf words) lane = words lane := by
  have cases : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by
    have bound := lane.isLt
    omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact BitVec.extractLsb'_append_eq_right
  · change ((words 3 ++ words 2 ++ words 1) ++ words 0).extractLsb' 16 16 = _
    rw [BitVec.extractLsb'_append_eq_of_le (by decide : 16 ≤ 16)]
    exact BitVec.extractLsb'_append_eq_right
  · change ((words 3 ++ words 2 ++ words 1) ++ words 0).extractLsb' 32 16 = _
    rw [BitVec.extractLsb'_append_eq_of_le (by decide : 16 ≤ 32)]
    rw [BitVec.extractLsb'_append_eq_of_le (by decide : 16 ≤ 32 - 16)]
    exact BitVec.extractLsb'_append_eq_right
  · change ((words 3 ++ words 2 ++ words 1) ++ words 0).extractLsb' 48 16 = _
    rw [BitVec.extractLsb'_append_eq_of_le (by decide : 16 ≤ 48)]
    rw [BitVec.extractLsb'_append_eq_of_le (by decide : 16 ≤ 48 - 16)]
    exact BitVec.extractLsb'_append_eq_left

/-- **Source:** Russinoff §§21.1 and 21.4, Theorem 21.1.
**Definition:** Merge the divider's cumulative exception bits into the incoming FPSCR.
**Rationale:** The upper control bits are independent of the eight returned flags.
**Formalization:** Zero-extend the flags before taking the bitwise OR. -/
def mergeStatus (fpscr : BitVec 32) (raised : BitVec 8) : BitVec 32 :=
  fpscr ||| raised.zeroExtend 32

/-- **Source:** Russinoff §§21.1 and 21.4, Theorem 21.1.
**Statement:** Status merging preserves the upper control bits and ORs each lower flag.
**Proof:** Use the bitwise OR rule and the zero-extension rule at the selected index.
**Formalization:** A 32-bit index can select any FPSCR bit. -/
theorem mergeStatus_bit (fpscr : BitVec 32) (raised : BitVec 8) (bit : Nat) :
    (mergeStatus fpscr raised).getLsbD bit = (fpscr.getLsbD bit || raised.getLsbD bit) := by
  unfold mergeStatus
  rw [BitVec.getLsbD_or]
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  by_cases h : bit < 32
  · simp [h]
  · have hz : raised.getLsbD bit = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [h, hz]

/-- **Source:** Russinoff §21.1, scalar result of the lane operation.
**Definition:** One encoded quotient and the eight newly raised exception bits.
**Rationale:** Data packing and status aggregation have distinct connections.
**Formalization:** The type records the width of the encoded quotient. -/
structure LaneResult (width : Nat) where
  data : BitVec width
  raised : BitVec 8

/-- **Source:** Russinoff §21.1, the packed data and exception results.
**Definition:** Packed 64-bit data and the cumulative FPSCR.
**Rationale:** The vector's lane layout changes its data interpretation while status is shared.
**Formalization:** The accumulated flags are already merged into the incoming FPSCR. -/
structure PackedResult where
  data : BitVec 64
  fpscr : BitVec 32

/-- **Source:** Russinoff §21.1, single-precision vectors.
**Definition:** Run a binary32 divider lane on both fields and combine their outputs.
**Rationale:** Each lane sees only its corresponding fields, and exception flags accumulate.
**Formalization:** The scalar divider is supplied through its typed word interface. -/
def runSingle (divide : BitVec 32 → BitVec 32 → LaneResult 32)
    (lhs rhs : BitVec 64) (fpscr : BitVec 32) : PackedResult :=
  let lanes := fun lane => divide (extractSingle lhs lane) (extractSingle rhs lane)
  ⟨packSingle (fun lane => (lanes lane).data),
    mergeStatus fpscr ((lanes 0).raised ||| (lanes 1).raised)⟩

/-- **Source:** Russinoff §21.1, half-precision vectors.
**Definition:** Run a binary16 divider lane on all four fields and combine their outputs.
**Rationale:** Each lane sees its corresponding fields, and exception flags accumulate.
**Formalization:** The scalar divider is supplied through its typed word interface. -/
def runHalf (divide : BitVec 16 → BitVec 16 → LaneResult 16)
    (lhs rhs : BitVec 64) (fpscr : BitVec 32) : PackedResult :=
  let lanes := fun lane => divide (extractHalf lhs lane) (extractHalf rhs lane)
  ⟨packHalf (fun lane => (lanes lane).data),
    mergeStatus fpscr ((lanes 0).raised ||| (lanes 1).raised ||| (lanes 2).raised ||| (lanes 3).raised)⟩

/-- **Source:** Russinoff §21.1, single-precision vectors.
**Statement:** Each encoded vector result is the scalar divider's result on that operand pair.
**Proof:** Project the lane through the packing operation.
**Formalization:** The statement applies to both lane indices and every divider callback. -/
theorem runSingle_lane (divide : BitVec 32 → BitVec 32 → LaneResult 32)
    (lhs rhs : BitVec 64) (fpscr : BitVec 32) (lane : Fin 2) :
    extractSingle (runSingle divide lhs rhs fpscr).data lane =
      (divide (extractSingle lhs lane) (extractSingle rhs lane)).data := by
  simp only [runSingle, extractSingle_pack]

/-- **Source:** Russinoff §21.1, half-precision vectors.
**Statement:** Each encoded vector result is the scalar divider's result on that operand pair.
**Proof:** Project the lane through the packing operation.
**Formalization:** The statement applies to all four lane indices and every divider callback. -/
theorem runHalf_lane (divide : BitVec 16 → BitVec 16 → LaneResult 16)
    (lhs rhs : BitVec 64) (fpscr : BitVec 32) (lane : Fin 4) :
    extractHalf (runHalf divide lhs rhs fpscr).data lane =
      (divide (extractHalf lhs lane) (extractHalf rhs lane)).data := by
  simp only [runHalf, extractHalf_pack]

/-- **Source:** Russinoff §§21.1 and 21.4, Theorem 21.1.
**Statement:** Each single-precision vector status bit comes from the old status or a lane.
**Proof:** Apply the status merge theorem and expand each lane's part of the OR.
**Formalization:** Control bits are covered because reading past the flag word gives zero. -/
theorem runSingle_status (divide : BitVec 32 → BitVec 32 → LaneResult 32)
    (lhs rhs : BitVec 64) (fpscr : BitVec 32) (bit : Nat) :
    let raised := fun lane => (divide (extractSingle lhs lane) (extractSingle rhs lane)).raised.getLsbD bit
    (runSingle divide lhs rhs fpscr).fpscr.getLsbD bit = (fpscr.getLsbD bit || (raised 0 || raised 1)) := by
  simp only [runSingle, mergeStatus_bit, BitVec.getLsbD_or]

/-- **Source:** Russinoff §§21.1 and 21.4, Theorem 21.1.
**Statement:** Each half-precision vector status bit comes from the old status or a lane.
**Proof:** Apply the status merge theorem and expand each lane's part of the OR.
**Formalization:** Control bits are covered because reading past the flag word gives zero. -/
theorem runHalf_status (divide : BitVec 16 → BitVec 16 → LaneResult 16)
    (lhs rhs : BitVec 64) (fpscr : BitVec 32) (bit : Nat) :
    let raised := fun lane => (divide (extractHalf lhs lane) (extractHalf rhs lane)).raised.getLsbD bit
    (runHalf divide lhs rhs fpscr).fpscr.getLsbD bit =
      (fpscr.getLsbD bit || (raised 0 || raised 1 || raised 2 || raised 3)) := by
  simp only [runHalf, mergeStatus_bit, BitVec.getLsbD_or]

end FormalArithmetic.Datapath.Radix2
