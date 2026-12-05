import FormalArithmetic.SRT.Division
import FormalArithmetic.Add.CarrySave
import FormalArithmetic.Model.Language
import FormalArithmetic.Float.Rounding

/-!
# Two radix-8 digits per divider cycle

In pencil-and-paper division a quotient digit must fit before the next
subtraction can begin. An SRT divider can afford to choose a digit a little
too large. A later negative digit compensates, provided the remainder stays
within a proved bound. That freedom lets the circuit choose from the high
bits of the remainder while the low bits are still held in two separate
rows. [SRT division](https://en.wikipedia.org/wiki/Division_algorithm#SRT_division).

One radix-8 digit advances three binary places. Russinoff §§18.1–18.3
pairs two decisions per iterative clock, so each edge delivers six places.
The normalized divisor selects one table row for the entire operation.
The first digit comes from setup. For each subsequent pair, the challenge
is getting the estimate for the second decision soon enough.

The redundant residual has two 71-bit rows. At scale $2^{67}$ their
difference gives the signed residual modulo $2^{71}$ (Eq. 18.3). In the
carry-save update below, complementing the shifted carry row turns a sum
back into a difference. Thus there is no carry-propagating subtraction
between the two rows on the feedback path. The quotient update chooses
from the previous quotient and its predecessor and appends three bits.

For example, dividing $7/8$ by $3/4$ selects digit 1 during setup.
The remainder is $1/8$. Two further decisions with the reference
estimator produce digits 1 and 3, and the observed quotient is $75/64$.
The precomputed estimate used in the second half of the RTL cycle
has a separate accuracy obligation in Lemma 18.6. The paired arithmetic
model takes estimates at that interface; the executable reference uses
floors of the exact shifted remainder.

At the last digit boundary the residual sign selects the stored quotient
or its predecessor. A zero residual certifies an exact result on that grid.
For a precision of $p$ bits, $\lceil p/6\rceil$ paired cycles provide
enough fractional bits for the guard decision. The low computed bit and
the exactness of the remaining tail give guard and sticky for Chapter 6
rounding. The theorem about `roundedQuotient` includes both the signed
rounded significand and its inexact flag. For HP, SP and DP the iterative
body requires 2, 4 and 9 clocks respectively (§18.4).

![Chapter 18 schedule. Two estimate and update blocks lie between the old and new quotient and remainder registers.](reader-figure:radix8-paired-clock)

The diagram shows the source clock grouping. The intermediate result between
the two blocks is a wire value used in the proof. `observed_eq` relates the
reference schedule to the Chapter 10 digit count, while the
RS10 circuit has its own word-level estimate theorem. For a hardware
comparison, the diagrams in Harris, Oberman and Horowitz show which
dependencies remain when selection or remainder formation overlaps the
preceding stage. [SRT Division Architectures and Implementations](https://doi.org/10.1109/ARITH.1997.614875)
([open paper](https://pages.hmc.edu/harris/research/SRT.pdf)).

-/

namespace FormalArithmetic.Datapath.Radix8

open FormalArithmetic.SRT

/-- **Source:** Russinoff §18.3, Lemma 18.6(d) and §8.1, Lemma 8.7.
**Definition:** Compressor stage for a 71-bit redundant remainder, with the already selected
signed divisor multiple $-qD$ as its third input (§18.3).
**Rationale:** The carry-save representation updates every column in parallel.
**Formalization:** The third input is the signed divisor multiple. The output represents a difference. -/
def updateRows (pos neg multiple : BitVec 71) : BitVec 71 × BitVec 71 :=
  let rows := Add.compress3 (8 * pos) (~~~(8 * neg)) multiple
  (rows.1, ~~~(2 * rows.2))

/-- **Source:** Russinoff Eq. (18.3) and Lemma 18.6(d).
**Statement:** The compressor updates the encoded difference modulo $2^{71}$, the
word-level form of the residual recurrence in Eq. (18.3).
**Proof:** Reduce the exact compressor identity modulo the word width and account for both complements.
**Formalization:** The identity is a 71-bit equality, so wraparound is explicit. -/
theorem updateRows_correct (pos neg multiple : BitVec 71) :
    let rows := updateRows pos neg multiple
    rows.1 - rows.2 = 8 * (pos - neg) + multiple := by
  let rows := Add.compress3 (8 * pos) (~~~(8 * neg)) multiple
  have eqn := Add.compress3_correct (8 * pos) (~~~(8 * neg)) multiple
  change _ = rows.1.toNat + 2*rows.2.toNat at eqn
  change rows.1 - ~~~(2 * rows.2) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_not,
    show (8 : BitVec 71).toNat = 8 from rfl, show (2 : BitVec 71).toNat = 2 from rfl] at eqn ⊢
  have p := pos.isLt
  have n := neg.isLt
  omega

/-- **Source:** Russinoff §18.3, on-the-fly quotient conversion.
**Definition:** On-the-fly update. A negative suffix borrows a unit in the prefix.
For the decremented result, zero also borrows (§18.3).
**Rationale:** The predecessor provides a ready-made borrow from the prefix.
**Formalization:** Represent the suffix by its residue modulo eight. -/
def appendDigit (q qm digit : Int) : Int × Int :=
  ((if digit < 0 then qm else q) * 8 + digit % 8,
   (if digit ≤ 0 then qm else q) * 8 + (digit - 1) % 8)

/-- **Source:** Russinoff §18.3, on-the-fly quotient conversion.
**Statement:** Both concatenations implement the signed digit recurrence, including
the borrow for a digit of zero in the decremented quotient.
**Proof:** Split on the sign test and evaluate the three-bit suffix over the legal digit interval.
**Formalization:** The mathematical prefixes are integers with no implicit truncation. -/
theorem appendDigit_correct (q digit : Int) (lo : -4 ≤ digit) (hi : digit ≤ 4) :
    appendDigit q (q - 1) digit = (8 * q + digit, 8 * q + digit - 1) := by
  unfold appendDigit
  congr 1 <;> split <;> omega

/-- **Source:** Russinoff §18.3, Lemma 18.6(b).
**Definition:** Direct RS10 estimate by subtracting bits 67 through 58 of the two rows.
**Rationale:** The top slices can be subtracted with a short adder.
**Formalization:** Both inputs are 71-bit words and the 10-bit result is interpreted as signed. -/
def directEstimate (p n : BitVec 71) : BitVec 10 :=
  p.extractLsb' 58 10 - n.extractLsb' 58 10

/-- **Source:** Russinoff §18.3, proof of Lemma 18.6(b).
**Statement:** The high slices approximate the scaled remainder within one unit of the
10-bit estimate grid, even when the two full words have wrapped.
**Proof:** Separate the upper and lower parts by division at bit 58; the difference of two low parts has magnitude less than one estimate unit.
**Formalization:** The integer wrap count handles all modular representatives. The range hypotheses exclude signed 10-bit overflow. -/
theorem directEstimate_error (p n : BitVec 71) (r : Int) (wrap : Int)
    (rep : r = (p.toNat : Int) - n.toNat + 2^71*wrap)
    (low : -(2^67-2^58) < r) (high : r < 2^67-2^58) :
    -(2^58) < r-2^58*(directEstimate p n).toInt ∧
      r-2^58*(directEstimate p n).toInt < 2^58 := by
  let hi := p.toNat / 2^58
  let lo := n.toNat / 2^58
  let a : Int := hi - (lo : Int) + 2^13*wrap
  have pbound := Nat.div_add_mod p.toNat (2^58)
  have nbound := Nat.div_add_mod n.toNat (2^58)
  have plow := Nat.mod_lt p.toNat (by decide : 0 < 2^58)
  have nlow := Nat.mod_lt n.toNat (by decide : 0 < 2^58)
  have diff : -(2^58) < r-2^58*a ∧ r-2^58*a < 2^58 := by
    dsimp [a, hi, lo]
    omega
  have same : directEstimate p n = BitVec.ofInt 10 a := by
    apply BitVec.eq_of_toNat_eq
    simp only [directEstimate, BitVec.toNat_sub, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt]
    dsimp [a,hi,lo]
    omega
  rw [same, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  exact diff

/-- **Source:** Russinoff §§18.1–18.3 and Figure 10.3.
**Definition:** One digit decision with the signed estimate expressed in units of 1/64.
**Rationale:** Divisor bits choose the table row and the short signed estimate chooses the column.
**Formalization:** Use the verified Chapter 10 selector. -/
def digit (d : Rat) (s : State) (estimate : Int) : State :=
  divStep 8 d s (div8Digit (div8Bin d) estimate)

/-- **Source:** Russinoff §18.1, paired radix-8 iterations.
**Definition:** A whole iterative cycle. Its second estimate pertains to the intermediate
digit state; the two estimates need not come from the same circuit.
**Rationale:** Two related digit decisions contribute six quotient bits per iterative clock.
**Formalization:** The second call reads the state produced by the first. -/
def cycle (d : Rat) (s : State) (first second : Int) : State :=
  digit d (digit d s first) second

/-- **Source:** Russinoff Lemma 18.6(a,b) and Lemma 10.8.
**Definition:** Error contract for either of the 10-bit estimate paths in Lemma 18.6.
**Rationale:** An interval of accuracy allows different paths to feed the same lookup table.
**Formalization:** The integer estimate has six implied fractional bits. -/
def Accurate (s : State) (estimate : Int) : Prop :=
  (estimate : Rat) - 1 ≤ 64 * (8 * s.remainder) ∧
    64 * (8 * s.remainder) ≤ (estimate : Rat) + 1

/-- **Source:** Russinoff §18.3, Lemma 18.6(b).
**Statement:** The direct high-slice estimate satisfies the table input contract when
the two rows decode to a normalized fixed-point remainder.
**Proof:** Scale the integer slice-error inequality by the fixed-point place to obtain the rational error budget.
**Formalization:** The decoded residual has 67 fractional bits. -/
theorem directEstimate_accurate (p n : BitVec 71) (s : State) (r wrap : Int)
    (rep : r = (p.toNat : Int) - n.toNat + 2^71*wrap)
    (low : -(2^67-2^58) < r) (high : r < 2^67-2^58)
    (decode : s.remainder = (r : Rat) / 2^67) :
    Accurate s (directEstimate p n).toInt := by
  obtain ⟨lo, hi⟩ := directEstimate_error p n r wrap rep low high
  let e := (directEstimate p n).toInt
  have l : -(2^58 : Rat) < (r : Rat)-2^58*(e : Rat) := by
    simpa only [Rat.intCast_neg, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat] using (Rat.intCast_lt_intCast.mpr lo)
  have h : (r : Rat)-2^58*(e : Rat) < (2^58 : Rat) := by
    simpa only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat] using (Rat.intCast_lt_intCast.mpr hi)
  unfold Accurate
  rw [decode]
  change (e : Rat) - 1 ≤ 64*(8*((r : Rat)/2^67)) ∧ _
  grind

/-- **Source:** Russinoff Lemma 18.6(c).
**Statement:** Either estimate path can be substituted once its error is established.
The residual bound then holds at both digit boundaries.
**Proof:** Apply the table theorem successively to each estimate and the same divisor bin.
**Formalization:** No equality between the two estimation algorithms is required. -/
theorem cycle_bound (d : Rat) (dl : 1/2 ≤ d) (dh : d < 1)
    (s : State) (a b : Int) (initial : -(4/7*d) ≤ s.remainder ∧ s.remainder ≤ 4/7*d)
    (first : Accurate s a) (second : Accurate (digit d s a) b) :
    let t := cycle d s a b;
    -(4/7*d) ≤ t.remainder ∧ t.remainder ≤ 4/7*d := by
  have bin := div8Bin_range d dl dh
  have mid := div8_correct _ _ _ _ bin.1 bin.2 initial.1 initial.2 first.1 first.2
  exact div8_correct _ _ _ _ bin.1 bin.2 mid.1 mid.2 second.1 second.2

/-- **Source:** Russinoff §18.1, initialization and iterative phase.
**Definition:** Reference driver observed at successive clock boundaries; clock zero here
means the end of setup, which has already produced one digit.
**Rationale:** The initial digit makes the total after c iterative clocks equal to 2c+1.
**Formalization:** Use the exact-floor estimator to obtain a deterministic arithmetic reference. -/
def observed (x d : Rat) : Nat → State
  | 0 => digit d (divInit x 8) (64 * (8 * (divInit x 8).remainder)).floor
  | c+1 =>
    let s := observed x d c
    let a := (64 * (8 * s.remainder)).floor
    let m := digit d s a
    cycle d s a (64 * (8 * m.remainder)).floor

/-- **Source:** Russinoff §18.1 and Chapter 10 recurrence.
**Statement:** Every observed state agrees with Chapter 10 after $1+2c$ digits.
**Proof:** Induct on the clock count and unfold two reference digit decisions.
**Formalization:** Only the iterative phase is counted. -/
theorem observed_eq (x d : Rat) (c : Nat) :
    observed x d c = div8 x d (2*c+1) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [show 2*(c+1)+1 = (2*c+1)+1+1 by omega]
    simp only [observed, ih, cycle, digit, div8, run]

/-- **Source:** Russinoff Lemma 18.6 and Eq. (10.7).
**Statement:** Numerical error at clock boundaries follows from the digit invariant.
**Proof:** Rewrite using the cycle correspondence and apply the radix-8 error theorem.
**Formalization:** Quantify over all normalized inputs in the stated range and all clock indices. -/
theorem observed_error (x d : Rat) (dl : 1/2 ≤ d) (dh : d < 1)
    (xl : 0 < x) (xh : x < 2*d) (c : Nat) :
    let q := (observed x d c).value
    let u := 8*(1/8 : Rat)^(2*c+1)
    q - (4/7)*u ≤ x/d ∧ x/d ≤ q + (4/7)*u := by
  rw [observed_eq]
  exact div8_error x d dl dh xl xh _

open FormalArithmetic.Model

/-- **Source:** Russinoff §18.3, Lemma 18.6(b).
**Definition:** Typed syntax tree for the direct ten-bit estimate path.
**Rationale:** Both high slices are available concurrently to the narrow subtractor.
**Formalization:** The two inputs are the 71-bit redundant residual words. -/
def estimateExpr : Expr [.word 71, .word 71] (.word 10) :=
  .binary .sub (.unary (.slice 58 10) (.var .here))
    (.unary (.slice 58 10) (.var (.there .here)))

/-- **Source:** Russinoff §18.3, direct RS10 estimate.
**Statement:** The lowered circuit evaluates to the certified word-level estimate.
**Proof:** Apply the Chapter 15 lowering theorem and compute the typed reads.
**Formalization:** The equality holds for all pairs of 71-bit words. -/
theorem estimateExpr_correct (p n : BitVec 71) :
    estimateExpr.lower.eval (Env.push p (Env.push n Env.empty)) = directEstimate p n := by
  rw [Expr.lower_correct]
  rfl

/-- **Source:** Russinoff §18.3, Lemma 18.7.
**Definition:** Integer quotient prefix from the sequence of selected digits.
**Rationale:** The integer coefficient permits a residual sign test before rounding.
**Formalization:** Use the reference selector and the normalized Chapter 10 driver. -/
def coefficient (x d : Rat) : Nat → Int
  | 0 => 0
  | j+1 =>
    let a := (64*(8*(div8 x d j).remainder)).floor
    8 * coefficient x d j + div8Digit (div8Bin d) a

/-- **Source:** Russinoff Lemma 18.7.
**Statement:** The stored integer coefficient times the current place gives the partial quotient.
**Proof:** Each digit multiplies the coefficient by eight and divides its place by eight.
**Formalization:** The initial zero coefficient is included. -/
theorem coefficient_value (x d : Rat) (j : Nat) :
    (div8 x d j).value = (div8 x d j).place * (coefficient x d j : Rat) := by
  induction j with
  | zero => simp [coefficient, div8, run, divInit]
  | succ j ih =>
    let s := div8 x d j
    let k := div8Digit (div8Bin d) (64*(8*s.remainder)).floor
    change s.value + s.place/8*(k : Rat) = s.place/8 * ((8*coefficient x d j+k : Int) : Rat)
    change s.value = s.place * _ at ih
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat]
    grind

/-- **Source:** Russinoff §§18.3–18.4, Lemmas 18.11–18.13.
**Definition:** Correct the final quotient using the sign of the residual.
**Rationale:** The error at the current digit place has magnitude below one.
A negative residual places the exact quotient just below the stored integer.
**Formalization:** The exactness output is asserted when the residual is zero. -/
def corrected (x d : Rat) (clock : Nat) : Int × Bool :=
  let r := (observed x d clock).remainder
  let q := coefficient x d (2*clock+1)
  (if r < 0 then q-1 else q, decide (r=0))

private theorem floor_adj (q : Int) (e : Rat) (lo : -1 < e) (hi : e < 1) :
    ((q : Rat)+e).floor = (if e < 0 then q-1 else q) ∧
    (((q : Rat)+e) = (((q : Rat)+e).floor : Rat) ↔ e=0) := by
  have eqn : e.floor = if e < 0 then -1 else 0 := by
    split
    · apply Int.le_antisymm
      · have : e.floor < (0 : Int) := Rat.floor_lt_iff.mpr (by exact ‹e < 0›)
        omega
      · apply Rat.le_floor_iff.mpr; grind
    · apply Int.le_antisymm
      · have : e.floor < (1 : Int) := Rat.floor_lt_iff.mpr hi
        omega
      · apply Rat.le_floor_iff.mpr; grind
  rw [Rat.add_comm (q : Rat) e, Rat.floor_add_intCast, eqn]
  split <;> simp only [Rat.intCast_add, Rat.intCast_neg, Rat.intCast_one, Rat.intCast_zero] <;> grind

/-- **Source:** Russinoff §18.4, Lemmas 18.11–18.13, normalized quotient.
**Statement:** Correction yields the floor of the exact quotient on the last
digit grid, together with exactness at that grid.
**Proof:** Decode the final prefix and residual, then bound their fractional correction.
**Formalization:** Dividing the exact quotient by the observed place gives the grid coordinates. -/
theorem corrected_spec (x d : Rat) (dl : 1/2 ≤ d) (dh : d < 1)
    (xl : 0 < x) (xh : x < 2*d) (c : Nat) :
    let z := x / d / (observed x d c).place
    corrected x d c = (z.floor, decide (z=(z.floor : Rat))) := by
  let j := 2*c+1
  let s := div8 x d j
  let q := coefficient x d j
  have hd : 0 < d := by grind
  have hrep : d*s.value+s.place*s.remainder = x :=
    divRun_represents x 8 d (by decide) _ j
  have hplace : s.place = 8*(8 : Rat)⁻¹^j := divRun_place x 8 d _ j
  have hpos : 0 < s.place := by
    rw [hplace]
    exact Rat.mul_pos (by decide) (Rat.pow_pos (by decide +kernel))
  have hq : s.value = s.place*(q : Rat) := coefficient_value x d j
  have ⟨l,h⟩ := div8_run_bound x d dl dh xl xh j
  change -(4/7*d) ≤ s.remainder at l
  change s.remainder ≤ 4/7*d at h
  have l' : -1 < s.remainder/d := (Rat.lt_div_iff hd).mpr (by grind)
  have h' : s.remainder/d < 1 := (Rat.div_lt_iff hd).mpr (by grind)
  have y : x/d/s.place = (q : Rat)+s.remainder/d := by
    have c1 := Rat.div_mul_cancel (a := x/d) (b := s.place) (by grind)
    have c2 := Rat.div_mul_cancel (a := x) (b := d) (by grind)
    have cancel := Rat.div_mul_cancel (a := s.remainder) (b := d) (by grind)
    grind
  have sign : s.remainder/d < 0 ↔ s.remainder < 0 := by rw [Rat.div_lt_iff hd]; simp
  have zero : s.remainder/d = 0 ↔ s.remainder = 0 := by
    have c1 := Rat.div_mul_cancel (a := s.remainder) (b := d) (by grind)
    constructor <;> intro eqn <;> grind
  have facts := floor_adj q (s.remainder/d) l' h'
  simp only [corrected, observed_eq]
  change (if s.remainder < 0 then q-1 else q, decide (s.remainder=0)) =
    ((x/d/s.place).floor, decide (x/d/s.place = ((x/d/s.place).floor : Rat)))
  rw [y]
  simp only [facts.2, zero]
  rw [facts.1]
  simp only [sign]


/-- **Source:** Russinoff §18.4, surplus quotient bits in Lemmas 18.12–18.13.
**Definition:** Drop excess low bits and test whether the quotient is exact on the coarser grid.
**Rationale:** A discarded one or a nonzero residual makes the result inexact.
**Formalization:** The Boolean component is positive for an exact quotient. -/
def coarsen (fine : Int × Bool) (dropped : Nat) : Int × Bool :=
  let scale : Int := 2^dropped
  (fine.1 / scale, fine.2 && decide (fine.1 % scale = 0))

/-- **Source:** Russinoff §18.4, truncation and sticky-bit extraction.
**Statement:** Dropping bits from a certified truncated integer and exactness flag
produces the correct quotient and exactness flag at the wider grid spacing.
**Proof:** Bound the rational by consecutive multiples of the integer scale.
The lower endpoint is attained exactly when the low bits and the fractional tail vanish.
**Formalization:** The theorem is independent of the source of the quotient digits. -/
theorem coarsen_spec (z : Rat) (dropped : Nat) :
    coarsen (z.floor, decide (z=(z.floor : Rat))) dropped =
      let y := z / 2^dropped
      (y.floor, decide (y=(y.floor : Rat))) := by
  let k : Int := 2^dropped
  let q := z.floor/k
  have kp : 0 < k := Int.pow_pos (by decide : (0 : Int) < 2)
  have kp' : 0 < (k : Rat) := Rat.intCast_pos.mpr kp
  have lowI : q*k ≤ z.floor := Int.ediv_mul_le _ (by omega)
  have highI : z.floor < (q+1)*k := (Int.ediv_lt_iff_lt_mul kp).mp (by dsimp [q]; omega)
  have low := Rat.intCast_le_intCast.mpr lowI
  have high := Rat.intCast_le_intCast.mpr (show z.floor+1 ≤ (q+1)*k by omega)
  simp only [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_one] at low high
  have zlo := Rat.floor_le z
  have zhi := Rat.lt_floor_add_one z
  simp only [Rat.intCast_add, Rat.intCast_one] at zhi
  have yf : (z/(k : Rat)).floor = q := by
    apply Int.le_antisymm
    · apply Int.le_of_lt_add_one
      apply Rat.floor_lt_iff.mpr
      apply (Rat.div_lt_iff kp').mpr
      rw [Rat.intCast_add, Rat.intCast_one]
      grind
    · apply Rat.le_floor_iff.mpr
      apply Decidable.byContradiction
      intro hn
      have hlt : z/(k : Rat) < (q : Rat) := by grind
      have := (Rat.div_lt_iff kp').mp hlt
      grind
  have exactness : z/(k : Rat) = (q : Rat) ↔ z=(z.floor : Rat) ∧ z.floor%k=0 := by
    have cancel := Rat.div_mul_cancel (a := z) (b := (k : Rat)) (by grind)
    constructor
    · intro eqn
      have zz : z = ((q*k : Int) : Rat) := by rw [Rat.intCast_mul]; grind
      have fl : z.floor = q*k := by rw [zz, Rat.floor_intCast]
      exact ⟨by rw [fl]; exact zz, by rw [fl]; simp⟩
    · rintro ⟨eqn, rem⟩
      have reconstruct := Int.emod_add_ediv_mul z.floor k
      change z.floor % k + q*k = z.floor at reconstruct
      have eqi : z.floor = q*k := by omega
      have eqr := Rat.intCast_inj.mpr eqi
      rw [Rat.intCast_mul] at eqr
      grind
  have castk : (k : Rat) = 2^dropped := by simp [k, Rat.intCast_pow]
  simp only [coarsen]
  change (q, decide (z=(z.floor : Rat)) && decide (z.floor%k=0)) = _
  rw [← castk, yf]
  simp [exactness]

/-- **Source:** Russinoff §§18.1 and 18.4, the quotient grid after paired cycles.
**Statement:** Each iterative cycle supplies six quotient places in binary.
**Proof:** Two radix-8 places divide the current unit by 64.
**Formalization:** The unit after setup is one. -/
theorem observed_grid (x d : Rat) (c : Nat) :
    (observed x d c).place * 2^(6*c) = 1 := by
  induction c with
  | zero => change (8/8 : Rat)*1=1; decide +kernel
  | succ c ih =>
    simp only [observed, cycle, digit, FormalArithmetic.SRT.divStep]
    rw [show 6*(c+1)=6*c+6 by omega]
    grind


/-- **Source:** Russinoff §18.4, Lemmas 18.12–18.13.
**Definition:** Produce a quotient prefix with the requested number of fractional
bits and its exactness bit from paired radix-8 cycles.
**Rationale:** An iterative clock supplies six bits; surplus positions contribute to sticky.
**Formalization:** This includes HP (11), SP (24), and DP (53) as choices of precision. -/
def quotientBits (x d : Rat) (p : Nat) : Int × Bool :=
  let clocks := (p+5)/6
  coarsen (corrected x d clocks) (6*clocks-p)

/-- **Source:** Russinoff §18.4, Lemmas 18.12–18.13.
**Statement:** The prefix and exactness bit agree with the exact normalized
quotient at the requested binary precision.
**Proof:** Prove that the current place is the inverse power of two and apply the floor-correction and coarsening theorems.
**Formalization:** One theorem covers every precision, including cases with surplus digits. -/
theorem quotientBits_correct (x d : Rat) (dl : 1/2 ≤ d) (dh : d < 1)
    (xl : 0 < x) (xh : x < 2*d) (p : Nat) :
    let z := 2^p*(x/d)
    quotientBits x d p = (z.floor, decide (z=(z.floor : Rat))) := by
  let c := (p+5)/6
  let u := (observed x d c).place
  have unit : u*2^(6*c) = 1 := observed_grid x d c
  have pos : 0 < (2 : Rat)^(6*c-p) := Rat.pow_pos (by decide)
  have splitPow : (2 : Rat)^(6*c) = 2^p*2^(6*c-p) := by
    have h : (2 : Int)^(6*c) = 2^p*2^(6*c-p) := by
      rw [← Int.pow_add, show p+(6*c-p)=6*c by dsimp [c]; omega]
    simpa only [Rat.intCast_pow, Rat.intCast_mul, Rat.intCast_ofNat] using Rat.intCast_inj.mpr h
  have units : x/d/u/2^(6*c-p) = 2^p*(x/d) := by
    have u_ne : u ≠ 0 := by grind
    have c1 := Rat.div_mul_cancel (a := x/d) (b := u) u_ne
    have c2 := Rat.div_mul_cancel (a := x/d/u) (b := 2^(6*c-p)) (by grind)
    grind
  change coarsen (corrected x d c) (6*c-p) = _
  rw [corrected_spec _ _ dl dh xl xh, coarsen_spec]
  change ((x/d/u/2^(6*c-p)).floor, _) = _
  rw [units]

open FormalArithmetic.Float

/-- **Source:** Russinoff §18.4 and Chapter 6 rounding.
**Definition:** Round a signed result using the retained integer, guard, and residual exactness.
**Rationale:** At half-grid resolution the low quotient bit is guard, and a nonzero unrepresented tail is sticky.
**Formalization:** The input integer is a magnitude and the output includes the inexact flag. -/
def roundGuarded (mode : RoundingMode) (negative : Bool) (spacing : Rat) (halfUnits : Int × Bool) :
    Rounded :=
  let index := halfUnits.1/2
  let guardBit := decide (halfUnits.1%2=1)
  let sticky := !halfUnits.2
  let inc := roundIncrement mode negative (decide (index%2=1)) guardBit sticky
  let result := ((index + (inc.toNat : Int) : Int) : Rat) * spacing
  ⟨if negative then -result else result, guardBit || sticky⟩

private theorem split_half (z : Rat) :
    let t := z/2
    let q := z.floor
    q/2=t.floor ∧ (decide (q%2=1), !decide (z=(q : Rat))) = guardSticky (t-t.floor) := by
  let q := z.floor
  let i := q/2
  have eqi : i=(z/2).floor := by
    exact congrArg Prod.fst (coarsen_spec z 1)
  have reco := Int.emod_add_ediv_mul q 2
  change q%2 + i*2 = q at reco
  have hi := Rat.lt_floor_add_one z
  have low := Rat.floor_le z
  change (q : Rat) ≤ z at low
  change z < ((q+1 : Int) : Rat) at hi
  simp only [Rat.intCast_add, Rat.intCast_one] at hi
  refine ⟨eqi, ?_⟩
  rw [← eqi]
  change (decide (q%2=1), !decide (z=(q : Rat))) = _
  by_cases h : q%2=1
  · have he : q=2*i+1 := by omega
    have hh := Rat.intCast_inj.mpr he
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat] at hh
    have g : 1/2 ≤ z/2-(i : Rat) := by grind
    have st : (z/2-(i : Rat) = 1/2) ↔ z=(q : Rat) := by constructor <;> intro <;> grind
    simp [guardSticky, h, g, st]
  · have he : q=2*i := by omega
    have hh := Rat.intCast_inj.mpr he
    simp only [Rat.intCast_mul, Rat.intCast_ofNat] at hh
    have g : ¬ (1/2 ≤ z/2-(i : Rat)) := by grind
    have st : (z/2-(i : Rat) = 0) ↔ z=(q : Rat) := by constructor <;> intro <;> grind
    simp [guardSticky, h, g, st]

/-- **Source:** Russinoff §18.4, combining quotient and sticky bits with rounding.
**Statement:** For every supported rounding mode, magnitude, and positive spacing,
a half-grid truncated coefficient and exactness bit suffice to round the signed input.
**Proof:** Split the integer coefficient into its retained prefix and guard bit.
Compare the residual exactness test to the fractional tail on the target grid.
**Formalization:** A positive magnitude permits an independent sign input. -/
theorem roundGuarded_correct (mode : RoundingMode) (negative : Bool) (spacing mag : Rat)
    (_sp : 0 < spacing) (mp : 0 < mag) :
    let z := 2*(mag/spacing)
    roundGuarded mode negative spacing (z.floor, decide (z=(z.floor : Rat))) =
      roundGrid mode spacing (if negative then -mag else mag) := by
  let z := 2*(mag/spacing)
  have ⟨idx, gs⟩ := split_half z
  have red : z/2 = mag/spacing := by dsimp [z]; grind
  simp only [red] at idx gs
  have g := congrArg Prod.fst gs
  have st := congrArg Prod.snd gs
  dsimp only at g st
  change roundGuarded mode negative spacing (z.floor, decide (z=(z.floor : Rat))) = _
  cases negative <;>
    simp [roundGuarded, roundGrid, show ¬ mag<0 by grind, show -mag<0 by grind]
  all_goals simp only [idx, g, st, and_self]


/-- **Source:** Russinoff §18.4, rounding the normalized quotient.
**Definition:** Round a signed quotient at spacing $2^{1-p}$ from its $p$ fractional bits and residual sticky.
**Rationale:** The normalized significand is in $[1,2)$, so the lowest computed bit is guard.
**Formalization:** The exponent and architecture-specific result encoding are downstream of this operation. -/
def roundedQuotient (mode : RoundingMode) (negative : Bool) (x d : Rat) (p : Nat) : Rounded :=
  roundGuarded mode negative (2/2^p) (quotientBits x d p)

/-- **Source:** Russinoff §18.4, normal finite significand rounding.
**Statement:** Rounded quotient value and inexactness agree with rounding the exact signed quotient.
**Proof:** Combine exact guard-grid truncation with the half-grid rounding contract.
**Formalization:** The target is an explicitly specified binary grid; the theorem applies to all rounding modes. -/
theorem roundedQuotient_correct (mode : RoundingMode) (negative : Bool)
    (x d : Rat) (dl : 1/2 ≤ d) (dh : d < 1) (xl : 0 < x) (xh : x < 2*d) (p : Nat) :
    roundedQuotient mode negative x d p =
      roundGrid mode (2/2^p) (if negative then -(x/d) else x/d) := by
  have dp : 0 < d := by grind
  have magPos : 0 < x/d := (Rat.lt_div_iff dp).mpr (by grind)
  have pp : (0 : Rat) < 2^p := Rat.pow_pos (by decide)
  have sp : (0 : Rat) < 2/2^p := (Rat.lt_div_iff pp).mpr (by grind)
  have cancel := Rat.div_mul_cancel (a := (2 : Rat)) (b := 2^p) (by grind)
  have cancel' := Rat.div_mul_cancel (a := x/d) (b := (2/2^p : Rat)) (by grind)
  have eqn : 2*(x/d/(2/2^p)) = 2^p*(x/d) := by grind
  have h := roundGuarded_correct mode negative (2/2^p) (x/d) sp magPos
  unfold roundedQuotient
  rw [quotientBits_correct _ _ dl dh xl xh]
  simpa only [eqn] using h

end FormalArithmetic.Datapath.Radix8
