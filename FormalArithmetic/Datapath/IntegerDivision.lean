import Std

/-!
# Variable-latency integer division

Computing $100/7$ as an integer requires only enough digits to distinguish
14 from 15. Shifting both magnitudes left by the same number of places moves
their leading ones without changing the quotient, provided both still fit. This divider
uses the positions of the operands’ leading ones to decide how many digits
to generate. Matthews and colleagues measure a related tradeoff in an FPGA
processor. Their variable-latency dividers exploit the distribution of
operands, and their benchmarks measure how often shorter divisions speed
up a whole program.
[Quick-Div: Rethinking Integer Divider Design for FPGA-based Soft-processors](https://doi.org/10.1145/3502492)
([open manuscript](https://zhenman.github.io/files/J7-TRETS2022-Quick-Div.pdf)).

Which integer is returned also depends on the sign. The signed instruction
gives $-100/7=-14$ after truncation toward zero. Dividing the most negative
signed integer by $-1$ gives a positive integer too large to represent,
so the output wraps to the same most-negative word. In Russinoff
§§19.1–19.4 both ports are 64 bits wide. In 32-bit mode the instruction
reads the *upper* half of each input port.
[Two’s-complement range](https://en.wikipedia.org/wiki/Two%27s_complement).

For magnitudes $a,b$, the difference $h$ of their leading exponents
determines the work. Normalize the divisor to $D=2^h b$, select a first
digit during setup, then produce $m=\lceil h/3\rceil$ further radix-8
digits. After $j$ further digits, the two feedback values satisfy
$8^j a = qD + r$. The comparator bank in this model inspects the exact
integer residual and selects the closest multiple of $D$ among the nine
signed digits. The exact comparisons give a reference
recurrence with a stronger residual bound. The word circuit feeds short
estimates to the Chapter 18 table. The clock schedule
below follows §19.3, including its short penultimate cycle.

For $100/7$, $h=4$, $D=112$, and setup gives $(q,r)=(1,-12)$.
The two subsequent digits are $-1$ and $1$, giving $(57,16)$.
Two excess low quotient bits are dropped, giving 14. A negative residual
would request the decremented quotient before that shift. The invariant
proves why those tests yield the exact truncation.
-/

namespace FormalArithmetic.Datapath.IntegerDivision

/-- **Source:** Russinoff §§19.3 and 10.3, exact selector variant.
**Definition:** Signed radix-8 digit from eight parallel midpoint comparisons.
**Rationale:** Midpoints choose the nearest legal multiple, bounding the new residual by half the divisor.
**Formalization:** This reference uses full integer comparisons in place of the abbreviated RTL estimate. -/
def nearestDigit (r d : Int) : Int :=
  if 2*r < -7*d then -4 else if 2*r < -5*d then -3
  else if 2*r < -3*d then -2 else if 2*r < -d then -1
  else if 2*r < d then 0 else if 2*r < 3*d then 1
  else if 2*r < 5*d then 2 else if 2*r < 7*d then 3 else 4

private theorem nearest_bound (r d : Int) (_hd : 0 < d)
    (lo : -8*d ≤ 2*r) (hi : 2*r ≤ 8*d) :
    -d ≤ 2*(r-nearestDigit r d*d) ∧ 2*(r-nearestDigit r d*d) ≤ d := by
  unfold nearestDigit
  repeat' split
  all_goals omega

/-- **Source:** Russinoff §19.3, signed-digit iteration.
**Definition:** Signed quotient prefix and residual on the aligned integer scale.
**Rationale:** The two fields reconstruct the shifted dividend after each decision.
**Formalization:** Both coordinates use signed integers for the arithmetic model. -/
structure Digits where
  quotient : Int
  residual : Int
deriving DecidableEq, Repr

/-- **Source:** Russinoff §19.3, first digit before the iterative loop.
**Definition:** The first digit is computed from the normalized operands.
**Rationale:** Aligning the divisor bounds the initial quotient to less than two.
**Formalization:** Inputs use the common integer scale. -/
def start (a d : Int) : Digits :=
  let k := nearestDigit a d
  ⟨k, a-k*d⟩

/-- **Source:** Russinoff §19.3 and Eq. (10.4).
**Definition:** A digit advances three places and subtracts the selected divisor multiple.
**Rationale:** The new contribution to the quotient cancels the corresponding subtraction from the residual.
**Formalization:** Multiplication by eight represents the radix shift. -/
def step (d : Int) (s : Digits) : Digits :=
  let k := nearestDigit (8*s.residual) d
  ⟨8*s.quotient+k, 8*s.residual-k*d⟩

/-- **Source:** Russinoff §19.3, iterative phase.
**Definition:** Arithmetic state after the first digit and $j$ additional decisions.
**Rationale:** An index over digits includes intermediate observations within a paired cycle.
**Formalization:** The zero index already contains the setup digit. -/
def digitsAt (a d : Int) : Nat → Digits
  | 0 => start a d
  | j+1 => step d (digitsAt a d j)

/-- **Source:** Russinoff §19.3 and Eqs. (10.3)–(10.4), exact selector variant.
**Statement:** The integer reconstruction equation and the nearest-digit residual bound
hold after every digit, including setup.
**Proof:** Induct on the digit count using the midpoint inequalities and the reconstruction identity.
**Formalization:** The stronger half-divisor bound applies to this exact selector. -/
theorem digitsAt_invariant (a d : Int) (hd : 0 < d) (ha : 0 ≤ a) (small : a < 2*d)
    (j : Nat) :
    let s := digitsAt a d j
    8^j*a = s.quotient*d+s.residual ∧ -d ≤ 2*s.residual ∧ 2*s.residual ≤ d := by
  induction j with
  | zero =>
    simp only [digitsAt, start, Int.pow_zero, Int.one_mul]
    exact ⟨by grind, nearest_bound a d hd (by omega) (by omega)⟩
  | succ j ih =>
    obtain ⟨eqn, lo, hi⟩ := ih
    have bound := nearest_bound (8*(digitsAt a d j).residual) d hd (by omega) (by omega)
    simp only [digitsAt, step, Int.pow_succ]
    exact ⟨by grind, bound⟩

/-- **Source:** Russinoff §19.3, Eq. (19.8) and the three cases following it.
**Definition:** The cumulative number of post-setup digits after the given clock.
For an odd demand of at least three digits the penultimate clock emits
one, leaving two for the final clock and its incremented-quotient path.
**Rationale:** The incremented quotient output can reuse the final two-digit circuit.
**Formalization:** The schedule saturates after termination. -/
def completedDigits (m clock : Nat) : Nat :=
  let count := (m+1)/2
  if count ≤ clock then m
  else if m%2 = 1 ∧ clock+1 = count then 2*clock-1 else 2*clock

/-- **Source:** Russinoff §19.3, Eq. (19.8).
**Statement:** The final iterative clock contains all scheduled digits, including the
special one-digit case of §19.3.
**Proof:** Evaluate the saturated count at the final clock.
**Formalization:** The demand counts digits after setup. -/
theorem completedDigits_last (m : Nat) : completedDigits m ((m+1)/2) = m := by
  simp [completedDigits]

/-- **Source:** Russinoff §19.3, three scheduling cases.
**Statement:** One iterative clock consumes one or two digits until its terminal index.
**Proof:** Split on the clock and parity conditions and use integer arithmetic on the indices.
**Formalization:** The claim ranges over active iterative clocks. -/
theorem completedDigits_step (m c : Nat) (active : c < (m+1)/2) :
    completedDigits m c + 1 ≤ completedDigits m (c+1) ∧
    completedDigits m (c+1) ≤ completedDigits m c + 2 := by
  simp only [completedDigits]
  repeat' split
  all_goals omega

/-- **Source:** Russinoff §19.3, variable schedule.
**Definition:** Quotient observation at an iterative clock boundary.
**Rationale:** The same recurrence can model both one- and two-digit clocks.
**Formalization:** An observation carries the last fully computed digit state. -/
def clockState (a d : Int) (m c : Nat) : Digits :=
  digitsAt a d (completedDigits m c)


/-- **Source:** Russinoff §§19.1–19.4, reference datapath.
**Definition:** Magnitude divider with a zero path, a smaller-dividend path and a
power-of-two shift. Remaining operands take the signed-digit path.
**Rationale:** Discarding extra low digits after a residual-sign correction recovers the truncation.
**Formalization:** The power-of-two shortcut compares against the leading power and shifts; §19.2 describes a dedicated detector. -/
def magnitude (a b : Nat) : Nat :=
  if b = 0 ∨ a < b then 0
  else if b=2^b.log2 then a >>> b.log2
  else
    let h := a.log2 - b.log2
    let m := (h+2)/3
    let d : Int := 2^h * (b : Int)
    let s := clockState a d m ((m+1)/2)
    let corrected := if s.residual < 0 then s.quotient-1 else s.quotient
    (corrected / 2^(3*m-h)).toNat

private theorem normalized (a b : Nat) (hb : 0 < b) (ba : b ≤ a) :
    a < 2 * (2^(a.log2-b.log2)*b) := by
  have ⟨bl, _⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt hb)).mp (Eq.refl b.log2)
  have ⟨_, ah⟩ := (Nat.log2_eq_iff (show a ≠ 0 by omega)).mp (Eq.refl a.log2)
  have order := (Nat.le_log2 (show a ≠ 0 by omega)).mpr (Nat.le_trans bl ba)
  have ee : a.log2+1 = (a.log2-b.log2+1)+b.log2 := by omega
  rw [ee, Nat.pow_add, Nat.pow_succ] at ah
  have hh := Nat.mul_le_mul_left (2^(a.log2-b.log2)*2) bl
  grind

private theorem magnitude_core (a b : Nat) (hb : 0 < b) (ba : b ≤ a) :
    let h := a.log2-b.log2
    let m := (h+2)/3
    let d : Int := 2^h * (b : Int)
    let s := clockState a d m ((m+1)/2)
    let q := if s.residual < 0 then s.quotient-1 else s.quotient
    (q / 2^(3*m-h)).toNat = a/b := by
  let h := a.log2-b.log2
  let m := (h+2)/3
  let z : Int := 2^h
  let d : Int := z*b
  let f : Int := 2^(3*m-h)
  let s := digitsAt a d m
  have zpos : 0 < z := Int.pow_pos (by decide : (0 : Int) < 2)
  have fpos : 0 < f := Int.pow_pos (by decide : (0 : Int) < 2)
  have bpos : 0 < (b : Int) := by omega
  have dpos : 0 < d := Int.mul_pos zpos bpos
  have smallN := normalized a b hb ba
  have small : (a : Int) < 2*d := by
    dsimp [d, z, h]
    exact_mod_cast smallN
  obtain ⟨inv, lo, hi⟩ := digitsAt_invariant a d dpos (by omega) small m
  change 8^m*(a : Int) = s.quotient*d+s.residual at inv
  change -d ≤ 2*s.residual at lo
  change 2*s.residual ≤ d at hi
  let fixedQ := if s.residual < 0 then s.quotient-1 else s.quotient
  have floorEq : fixedQ = (8^m*(a : Int))/d := by
    apply Int.le_antisymm
    · apply (Int.le_ediv_iff_mul_le dpos).mpr
      dsimp [fixedQ]; split <;> grind
    · apply Int.le_of_lt_add_one
      apply (Int.ediv_lt_iff_lt_mul dpos).mpr
      dsimp [fixedQ]; split <;> grind
  have power : (8 : Int)^m = z*f := by
    change (8 : Int)^m = 2^h * 2^(3*m-h)
    rw [← Int.pow_add, show h+(3*m-h)=3*m by dsimp [m]; omega, Int.pow_mul]
    rfl
  have quotientEq : (8^m*(a : Int))/d/f = (a : Int)/b := by
    rw [Int.ediv_ediv_of_nonneg (by omega : 0 ≤ d), power]
    change z*f*(a : Int)/(z*(b : Int)*f) = _
    rw [show z*f*(a : Int) = (z*f)*a by rfl,
        show z*(b : Int)*f = (z*f)*b by grind]
    exact Int.mul_ediv_mul_of_pos _ _ (Int.mul_pos zpos fpos)
  simp only [clockState, completedDigits_last]
  change (fixedQ / f).toNat = a/b
  rw [floorEq, quotientEq]
  rfl

/-- **Source:** Russinoff §19.4, numerical part of Theorem 19.1.
**Statement:** The magnitude datapath, including its residual correction and power-of-two
shortcut, computes exact unsigned integer division.
**Proof:** Use the invariant to identify the corrected prefix as a floor, then cancel the alignment factors.
**Formalization:** This unsigned identity also covers a zero divisor. -/
theorem magnitude_correct (a b : Nat) : magnitude a b = a/b := by
  unfold magnitude
  split
  · rename_i low
    rcases low with rfl | lt
    · simp
    · exact (Nat.div_eq_of_lt lt).symm
  · rename_i active
    split
    · rename_i shift
      rw [Nat.shiftRight_eq_div_pow]
      exact congrArg (a / ·) shift.symm
    · exact magnitude_core a b (by omega) (by omega)

/-- **Source:** Russinoff Eqs. (19.1)–(19.2).
**Definition:** Decode the upper half of the input port in 32-bit mode (Eqs. 19.1–19.2).
**Rationale:** Selection precedes sign interpretation, including for packed 32-bit operands.
**Formalization:** The same function decodes both argument ports. -/
def operand (x : BitVec 64) (int32 signed : Bool) : Int :=
  if int32 then
    let w := x.extractLsb' 32 32
    if signed then w.toInt else (w.toNat : Int)
  else if signed then x.toInt else (x.toNat : Int)

/-- **Source:** Russinoff §19.1 and Theorem 19.1.
**Definition:** Encode the truncating quotient in the result port (Theorem 19.1).
**Rationale:** Apply the quotient sign once after the magnitude computation.
**Formalization:** The bit-vector conversion handles the signed overflow case. -/
def divide (x y : BitVec 64) (int32 signed : Bool) : BitVec 64 :=
  let a := operand x int32 signed
  let b := operand y int32 signed
  let q : Int := magnitude a.natAbs b.natAbs
  BitVec.ofInt 64 (if decide (a < 0) != decide (b < 0) then -q else q)

/-- **Source:** Russinoff Theorem 19.1.
**Statement:** For both widths and signs the result is the low 64 bits of the
quotient truncated toward zero. Integer division by zero returns zero.
**Proof:** Rewrite with magnitude correctness and inspect the four operand-sign cases.
**Formalization:** The specification uses Lean’s truncating integer division with zero result for a zero divisor. -/
theorem divide_correct (x y : BitVec 64) (int32 signed : Bool) :
    divide x y int32 signed =
      BitVec.ofInt 64 ((operand x int32 signed).tdiv (operand y int32 signed)) := by
  simp only [divide, magnitude_correct]
  generalize operand x int32 signed = a
  generalize operand y int32 signed = b
  apply congrArg (BitVec.ofInt 64)
  cases a <;> cases b <;> simp [Int.tdiv, Int.natAbs] <;> intro contra <;> exfalso <;> apply contra <;> omega

end FormalArithmetic.Datapath.IntegerDivision
