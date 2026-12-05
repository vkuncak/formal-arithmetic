import FormalArithmetic.Model.Trace
import FormalArithmetic.SRT.Division

/-!
# One fixed-point radix-4 division digit

Chapter 10's prescaled divider chooses a digit by inspecting a bounded
residual. On an actual bus the residual is a signed integer with an implied
binary point. Does the word calculation make the same decision as the
rational recurrence, especially just below zero? The circuit of §10.2
and Figure 10.2 answers that question one digit at a time. Its inputs are
the prescaled divisor `d`, the initial residual `x/4` and a zero quotient
prefix. Allow two extra fractional bits to represent `x/4` exactly if
the dividend `x` arrives as a fixed-point word.

The residual word holds the integer $S$ with $F=\mathit{extra}+5$
fractional bits, so $R=S/2^F$. The selector needs $\lfloor 32R\rfloor$.
An arithmetic right shift by `extra` positions sign-extends the word
and gives this floor even for negative residuals. Four signed thresholds
$-12,-3,4,13$ distinguish the five possible digits $-2$ through $2$.

A negative digit can correct an earlier choice without rewriting the
quotient so far. Starting with $x=7/8$ and $d=1$, the first three digits
are $1,-1,2$. They leave signed integer prefixes $1,3,14$ and residuals
$-1/8,1/2,0$. After digit $j$ the prefix has place value $4(1/4)^j$.
At digit three, $14/16$ is the exact quotient. In the circuit,
`digitStep` updates the scaled residual to $4S-kD$ and the prefix to
$4P+k$, where $k$ is the selected digit and $D$ is the scaled divisor.

`digitStep_refines` proves that one word update preserves the rational
meaning of the residual and prefix at the next digit index. The requested
digit limit determines their word widths. A one-digit-per-edge proof
harness uses `observe_represents` for the exact dividend identity and
`observe_bounds` for bounds on the quotient at every supported index.
-/

namespace FormalArithmetic.Model.Radix4

open FormalArithmetic.SRT

/-- **Source:** §10.2, signed radix-4 residuals and quotient digits.
**Definition:** Choose the shared register width from the fractional precision and requested run length.
**Rationale:** The residual has bounded magnitude while the integer quotient prefix grows with the number of digits.
**Formalization:** A common width simplifies the first circuit instance and its modular arithmetic proof. -/
def width (extra limit : Nat) : Nat := extra + 2 * limit + 9

/-- **Source:** Fig. 10.2 and Lemma 10.7, a fixed-point interpretation of the comparator's grid.
**Definition:** Use `extra + 5` fractional bits for the divisor and residual.
**Rationale:** The selector consumes the residual in units of one thirty-second.
**Formalization:** Express the exact binary scale as a rational power of two for use in specifications. -/
def scale (extra : Nat) : Rat := (2 : Rat) ^ (extra + 5)

/-- **Source:** §10.2, signed residual and scaled positive divisor.
**Definition:** Decode a signed fixed-point word by dividing the signed integer by the scale.
**Rationale:** The mathematical recurrence uses rational quantities and the circuit stores bit patterns.
**Formalization:** Interpret the bit pattern with `BitVec.toInt` before applying the scale. -/
def fixed {w : Nat} (extra : Nat) (word : BitVec w) : Rat :=
  (word.toInt : Rat) / scale extra

private theorem scale_pos (extra : Nat) : 0 < scale extra :=
  Rat.pow_pos (by decide)

private theorem twoPow_mono {left right : Nat} (le : left ≤ right) :
    (2 : Int) ^ left ≤ 2 ^ right := by
  have h := Nat.pow_le_pow_right Nat.zero_lt_two le
  exact_mod_cast h

private theorem selector (estimate : Int) :
    div4Digit estimate =
      if 13 ≤ estimate then 2 else if 4 ≤ estimate then 1 else
      if -3 ≤ estimate then 0 else if -12 ≤ estimate then -1 else -2 := by
  simp only [div4Digit, selectIndex, div4Threshold]
  change (-2 : Int) + ((if 13 ≤ estimate then 4 else if 4 ≤ estimate then 3 else
    if -3 ≤ estimate then 2 else if -12 ≤ estimate then 1 else 0 : Nat) : Int) = _
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

private theorem digit_range (estimate : Int) :
    -2 ≤ div4Digit estimate ∧ div4Digit estimate ≤ 2 := by
  rw [selector]
  split <;> try decide
  split <;> try decide
  split <;> try decide
  split <;> decide

private theorem floorIntDiv (value divisor : Int) (hp : 0 < divisor) :
    ((value : Rat) / (divisor : Rat)).floor = value / divisor := by
  have hr : 0 < (divisor : Rat) := Rat.intCast_pos.mpr hp
  apply Int.le_antisymm
  · rw [Int.le_ediv_iff_mul_le hp, ← Rat.intCast_le_intCast, Rat.intCast_mul]
    simpa [Rat.div_mul_cancel (Rat.ne_of_gt hr)] using
      Rat.mul_le_mul_of_nonneg_right (Rat.floor_le ((value : Rat) / (divisor : Rat)))
        (Rat.le_of_lt hr)
  · rw [Rat.le_floor_iff]
    apply Rat.not_lt.mp
    intro h
    have hh := (Rat.div_lt_iff hr).mp h
    rw [← Rat.intCast_mul, Rat.intCast_lt_intCast] at hh
    have hle := Int.ediv_mul_le value (by omega : divisor ≠ 0)
    omega

private theorem estimate_eq {w : Nat} (extra : Nat) (r : BitVec w) :
    (r.sshiftRight extra).toInt = (8 * (4 * fixed extra r)).floor := by
  have hn : 0 < ((2 ^ extra : Nat) : Int) := by norm_cast; exact Nat.pow_pos Nat.zero_lt_two
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, ← floorIntDiv _ _ hn]
  congr 1
  have hp : ((2 : Rat) ^ extra) ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
  have hs : scale extra = 32 * (2 : Rat) ^ extra := by
    unfold scale
    rw [show extra + 5 = extra + 1 + 1 + 1 + 1 + 1 by omega]
    simp only [Rat.pow_succ]
    grind
  simp only [fixed, Rat.intCast_natCast, Rat.natCast_pow]
  change (r.toInt : Rat) / 2 ^ extra = 8 * (4 * ((r.toInt : Rat) / scale extra))
  rw [hs]
  have h := Rat.div_mul_cancel (a := (r.toInt : Rat))
    (show 32 * (2 : Rat) ^ extra ≠ 0 by grind)
  have h' := Rat.div_mul_cancel (a := (r.toInt : Rat)) hp
  grind

private def digitAt (x d : Rat) (j : Nat) : Int :=
  div4Digit (8 * (4 * (div4 x d j).remainder)).floor

/-- **Source:** Eqs. (10.3)–(10.4), signed-digit quotient accumulation.
**Definition:** The integer represented by the first `j` signed radix-4 digits.
**Rationale:** Appending a digit shifts the integer prefix by two bits before adding the digit.
**Formalization:** Use the existing rational model to supply the same signed digit sequence. -/
def quotientPrefix (x d : Rat) : Nat → Int
  | 0 => 0
  | j + 1 => 4 * quotientPrefix x d j + digitAt x d j

private theorem prefix_range (x d : Rat) (j : Nat) :
    -(2 : Int) ^ (2 * j) < quotientPrefix x d j ∧ quotientPrefix x d j < (2 : Int) ^ (2 * j) := by
  induction j with
  | zero => change (-1 : Int) < 0 ∧ (0 : Int) < 1; decide
  | succ j ih =>
    have h := digit_range (8 * (4 * (div4 x d j).remainder)).floor
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Int.pow_succ, Int.pow_succ]
    unfold quotientPrefix digitAt
    omega

private theorem div4_succ (x d : Rat) (j : Nat) :
    div4 x d (j + 1) = divStep 4 d (div4 x d j) (digitAt x d j) := rfl

private theorem prefix_decodes (x d : Rat) (j : Nat) :
    (div4 x d j).value = (div4 x d j).place * (quotientPrefix x d j : Rat) := by
  induction j with
  | zero => simp [div4, run, divInit, quotientPrefix]
  | succ j ih =>
    rw [div4_succ, quotientPrefix]
    simp only [divStep, Rat.intCast_add, Rat.intCast_mul]
    have h := Rat.div_mul_cancel (a := (div4 x d j).place) (b := 4) (by decide)
    grind

private theorem literal_exact (extra limit : Nat) (literal : Int)
    (lo : -128 ≤ literal) (hi : literal < 128) :
    (BitVec.ofInt (width extra limit) literal).toInt = literal := by
  have h := twoPow_mono (show 7 ≤ width extra limit - 1 by unfold width; omega)
  change 128 ≤ (2 : Int) ^ (width extra limit - 1) at h
  exact BitVec.toInt_ofInt_eq_self (by unfold width; omega) (by omega) (by omega)

private def digitWord (extra limit : Nat) (estimate : BitVec (width extra limit)) :
    BitVec (width extra limit) :=
  let lit := BitVec.ofInt (width extra limit)
  if estimate.slt (lit 13) then
    if estimate.slt (lit 4) then
      if estimate.slt (lit (-3)) then
        if estimate.slt (lit (-12)) then lit (-2) else lit (-1)
      else lit 0
    else lit 1
  else lit 2

private theorem digitWord_eq (extra limit : Nat) (a : BitVec (width extra limit)) :
    digitWord extra limit a = BitVec.ofInt (width extra limit) (div4Digit a.toInt) := by
  simp only [digitWord, BitVec.slt_eq_decide, decide_eq_true_eq,
    literal_exact extra limit 13 (by decide) (by decide),
    literal_exact extra limit 4 (by decide) (by decide),
    literal_exact extra limit (-3) (by decide) (by decide),
    literal_exact extra limit (-12) (by decide) (by decide), selector]
  by_cases h13 : 13 ≤ a.toInt
  · simp [h13, Int.not_lt.mpr h13]
  by_cases h4 : 4 ≤ a.toInt
  · simp [h13, Int.lt_of_not_ge h13, h4, Int.not_lt.mpr h4]
  by_cases hn3 : -3 ≤ a.toInt
  · simp [h13, Int.lt_of_not_ge h13, h4, Int.lt_of_not_ge h4, hn3, Int.not_lt.mpr hn3]
  by_cases hn12 : -12 ≤ a.toInt
  · simp [h13, Int.lt_of_not_ge h13, h4, Int.lt_of_not_ge h4, hn3, Int.lt_of_not_ge hn3,
      hn12, Int.not_lt.mpr hn12]
  · simp [h13, Int.lt_of_not_ge h13, h4, Int.lt_of_not_ge h4, hn3, Int.lt_of_not_ge hn3,
      hn12, Int.lt_of_not_ge hn12]

private theorem fourWord_shift {w : Nat} (x : BitVec w) :
    x <<< 2 = BitVec.ofInt w (4 * x.toInt) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.mul_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.twoPow, Nat.shiftLeft_eq]

private theorem subWord_ofInt {w : Nat} (x y : Int) :
    BitVec.ofInt w x - BitVec.ofInt w y = BitVec.ofInt w (x - y) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

private theorem remainderWord_eq {w : Nat} (s d : BitVec w) (k : Int) :
    (s <<< 2) - BitVec.ofInt w k * d = BitVec.ofInt w (4 * s.toInt - k * d.toInt) := by
  have prod : BitVec.ofInt w k * d = BitVec.ofInt w (k * d.toInt) := by
    rw [BitVec.ofInt_mul, BitVec.ofInt_toInt]
  rw [fourWord_shift, prod, subWord_ofInt]

private theorem quotientWord_eq {w : Nat} (p : BitVec w) (k : Int) :
    (p <<< 2) + BitVec.ofInt w k = BitVec.ofInt w (4 * p.toInt + k) := by
  rw [fourWord_shift, BitVec.ofInt_add]

private theorem residual_fits (extra limit : Nat) (z : Int)
    (lo : -(3/4 : Rat) ≤ (z : Rat) / scale extra)
    (hi : (z : Rat) / scale extra ≤ 3/4) :
    (BitVec.ofInt (width extra limit) z).toInt = z := by
  have hp := scale_pos extra
  have hlo : -1 < (z : Rat) / scale extra := by grind
  have hhi : (z : Rat) / scale extra < 1 := by grind
  rw [Rat.lt_div_iff hp] at hlo
  rw [Rat.div_lt_iff hp] at hhi
  have cast_scale : scale extra = Rat.ofInt ((2 : Int) ^ (extra + 5)) := by
    change scale extra = ((2 ^ (extra + 5) : Int) : Rat)
    simp [scale]
  rw [Rat.neg_mul, Rat.one_mul, cast_scale] at hlo
  rw [Rat.one_mul, cast_scale] at hhi
  have hhi' : z < (2 : Int) ^ (extra + 5) := Rat.intCast_lt_intCast.mp hhi
  have hlo' : -(2 : Int) ^ (extra + 5) < z := by
    apply Rat.intCast_lt_intCast.mp
    change -((2 ^ (extra + 5) : Int) : Rat) < (z : Rat) at hlo
    simpa only [Rat.intCast_neg] using hlo
  have hw := twoPow_mono (show extra + 5 ≤ width extra limit - 1 by unfold width; omega)
  exact BitVec.toInt_ofInt_eq_self (by unfold width; omega) (by omega) (by omega)

private abbrev Registers (w : Nat) : List Ty := [.word w, .word w, .word w]

private abbrev Outputs (w : Nat) : List Ty := [.word w, .word w]

private def residualRef (w : Nat) : Ref (Registers w) (.word w) := .here
private def quotientRef (w : Nat) : Ref (Registers w) (.word w) := .there .here
private def divisorRef (w : Nat) : Ref (Registers w) (.word w) := .there (.there .here)

private def digitExpr {g : List Ty} {w : Nat} (r : Expr g (.word w)) (extra : Nat) :
    Expr g (.word w) :=
  .letE (.unary (.ashr extra) r) <|
    let lit (i : Int) : Expr (.word w :: g) (.word w) := .lit (BitVec.ofInt w i)
    let below (i : Int) : Expr (.word w :: g) .bit := .binary .slt (.var .here) (lit i)
    .mux (below 13)
      (.mux (below 4)
        (.mux (below (-3)) (.mux (below (-12)) (lit (-2)) (lit (-1))) (lit 0)) (lit 1))
      (lit 2)

private def updateResidual {g : List Ty} {w : Nat}
    (r d digit : Expr g (.word w)) : Expr g (.word w) :=
  .binary .sub (.unary (.shl 2) r) (.binary .mul digit d)

private def updatePrefix {g : List Ty} {w : Nat}
    (q digit : Expr g (.word w)) : Expr g (.word w) :=
  .binary .add (.unary (.shl 2) q) digit

/-- **Source:** §10.2 and Fig. 10.2, one prescaled radix-4 digit.
**Definition:** Lower and evaluate the combinational residual and prefix updates.
**Rationale:** The old residual selects the same signed digit for both outputs.
**Formalization:** The residual, prefix, and scaled divisor are input words to the two expression graphs. -/
def digitStep {w : Nat} (extra : Nat) (residual prefixWord divisor : BitVec w) :
    BitVec w × BitVec w :=
  let inputs : Env (Registers w) := Env.push residual (Env.push prefixWord (Env.push divisor Env.empty))
  let r : Expr (Registers w) (.word w) := .var (residualRef w)
  let q : Expr (Registers w) (.word w) := .var (quotientRef w)
  let d : Expr (Registers w) (.word w) := .var (divisorRef w)
  let k := digitExpr r extra
  ((updateResidual r d k).lower.eval inputs, (updatePrefix q k).lower.eval inputs)

private theorem digitStep_values (extra limit : Nat)
    (r q d : BitVec (width extra limit)) :
    let k := digitWord extra limit (r.sshiftRight extra)
    digitStep extra r q d = ((r <<< 2) - k * d, (q <<< 2) + k) := by
  simp only [digitStep, Expr.lower_correct]
  rfl

/-- **Source:** §10.2 and Fig. 10.2, prescaled radix-4 division.
**Definition:** An illustrative proof harness applies one digit transformation per edge.
**Rationale:** The harness exhibits the recurrence trace and keeps the divisor constant.
**Formalization:** The next-state drivers reuse the combinational expressions. The proof tracks indices through `limit` digits. -/
def program (extra limit : Nat) (initialResidual divisor : BitVec (width extra limit)) :
    RegisterProgram [] (Registers (width extra limit)) (Outputs (width extra limit)) :=
  let w := width extra limit
  let r : Expr (Registers w) (.word w) := .var (residualRef w)
  let q : Expr (Registers w) (.word w) := .var (quotientRef w)
  let d : Expr (Registers w) (.word w) := .var (divisorRef w)
  let k := digitExpr r extra
  { initial := Env.push initialResidual (Env.push (0 : BitVec w) (Env.push divisor Env.empty))
    next := .cons (updateResidual r d k) (.cons (updatePrefix q k) (.cons d .nil))
    observe := .cons r (.cons q .nil) }

private def noInputs : Nat → Env [] := fun _ => Env.empty

private theorem oldValues (extra limit : Nat)
    (initialResidual divisor : BitVec (width extra limit)) (state : Env (Registers (width extra limit))) :
    let r := state (residualRef (width extra limit))
    let q := state (quotientRef (width extra limit))
    let d := state (divisorRef (width extra limit))
    let k := digitWord extra limit (r.sshiftRight extra)
    let next := (program extra limit initialResidual divisor).step state Env.empty
    next (residualRef (width extra limit)) = (r <<< 2) - k * d ∧
      next (quotientRef (width extra limit)) = (q <<< 2) + k ∧
      next (divisorRef (width extra limit)) = d := by
  exact ⟨rfl, rfl, rfl⟩

private theorem prefix_fits (x d : Rat) (extra limit j : Nat) (hj : j ≤ limit) :
    (BitVec.ofInt (width extra limit) (quotientPrefix x d j)).toInt = quotientPrefix x d j := by
  have h := prefix_range x d j
  have hw := twoPow_mono (show 2 * j ≤ width extra limit - 1 by unfold width; omega)
  exact BitVec.toInt_ofInt_eq_self (by unfold width; omega) (by omega) (by omega)

private def representsState (extra limit : Nat) (x d : Rat) (divisor : BitVec (width extra limit))
    (j : Nat) (state : Env (Registers (width extra limit))) : Prop :=
  fixed extra (state (residualRef (width extra limit))) = (div4 x d j).remainder ∧
  (state (quotientRef (width extra limit))).toInt = quotientPrefix x d j ∧
  state (divisorRef (width extra limit)) = divisor

/-- **Source:** Eqs. (10.3)–(10.4) and Lemma 10.7, one preserved radix-4 iteration.
**Statement:** The combinational output words represent mathematical digit state `j + 1` whenever the input words represent state `j`.
**Proof:** Identify the digit using the fixed-point shift, then prove the exact signed decoding of each output.
**Formalization:** The theorem quantifies over all valid input words without a clock or trace hypothesis. -/
theorem digitStep_refines (extra limit : Nat)
    (r q divisor : BitVec (width extra limit))
    (x : Rat) (dl : 63/64 ≤ fixed extra divisor) (dh : fixed extra divisor ≤ 9/8)
    (xl : 0 < x) (xh : x < 2 * fixed extra divisor) (j : Nat) (hj : j + 1 ≤ limit)
    (hr : fixed extra r = (div4 x (fixed extra divisor) j).remainder)
    (hq : q.toInt = quotientPrefix x (fixed extra divisor) j) :
    let out := digitStep extra r q divisor
    fixed extra out.1 = (div4 x (fixed extra divisor) (j + 1)).remainder ∧
      out.2.toInt = quotientPrefix x (fixed extra divisor) (j + 1) := by
  have hk : digitWord extra limit (r.sshiftRight extra) =
      BitVec.ofInt (width extra limit) (digitAt x (fixed extra divisor) j) := by
    rw [digitWord_eq, estimate_eq, hr]; rfl
  let k := digitAt x (fixed extra divisor) j
  let z := 4 * r.toInt - k * divisor.toInt
  have decoded : (z : Rat) / scale extra = (div4 x (fixed extra divisor) (j + 1)).remainder := by
    have norm : (z : Rat) / scale extra = 4 * fixed extra r - (k : Rat) * fixed extra divisor := by
      simp only [z, fixed, Rat.intCast_sub, Rat.intCast_mul, Rat.div_def]
      grind
    rw [norm, hr, div4_succ]; rfl
  have bound := div4_run_bound x (fixed extra divisor) dl dh xl xh (j + 1)
  have lo : -(3/4 : Rat) ≤ (z : Rat) / scale extra := by rw [decoded]; grind
  have hi : (z : Rat) / scale extra ≤ 3/4 := by rw [decoded]; grind
  dsimp only
  rw [digitStep_values extra limit r q divisor, hk]
  refine ⟨?_, ?_⟩
  · change fixed extra ((r <<< 2) - BitVec.ofInt (width extra limit) k * divisor) = _
    rw [remainderWord_eq]
    change (((BitVec.ofInt (width extra limit) z).toInt : Int) : Rat) / scale extra = _
    rw [residual_fits extra limit z lo hi]
    exact decoded
  · change ((q <<< 2) + BitVec.ofInt (width extra limit) k).toInt = _
    rw [quotientWord_eq, hq, ← quotientPrefix, prefix_fits x (fixed extra divisor) extra limit (j + 1) hj]

private theorem step_matches (extra limit : Nat)
    (initialResidual divisor : BitVec (width extra limit))
    (x : Rat) (dl : 63/64 ≤ fixed extra divisor) (dh : fixed extra divisor ≤ 9/8)
    (xl : 0 < x) (xh : x < 2 * fixed extra divisor) (j : Nat) (hj : j + 1 ≤ limit)
    (state : Env (Registers (width extra limit)))
    (ih : representsState extra limit x (fixed extra divisor) divisor j state) :
    representsState extra limit x (fixed extra divisor) divisor (j + 1)
      ((program extra limit initialResidual divisor).step state Env.empty) := by
  rcases ih with ⟨hr, hq, hd⟩
  change state (divisorRef (width extra limit)) = divisor at hd
  let r := state (residualRef (width extra limit))
  let q := state (quotientRef (width extra limit))
  have h := digitStep_refines extra limit r q divisor x dl dh xl xh j hj hr hq
  dsimp only at h
  rw [digitStep_values extra limit r q divisor] at h
  obtain ⟨ur, uq, ud⟩ := oldValues extra limit initialResidual divisor state
  rw [hd] at ur
  refine ⟨?_, ?_, ud.trans hd⟩
  · change fixed extra ((program extra limit initialResidual divisor).step state Env.empty
      (residualRef (width extra limit))) = _
    rw [ur]
    exact h.1
  · change ((program extra limit initialResidual divisor).step state Env.empty
      (quotientRef (width extra limit))).toInt = _
    rw [uq]
    exact h.2

private theorem state_matches (extra limit : Nat)
    (initialResidual divisor : BitVec (width extra limit))
    (dl : 63/64 ≤ fixed extra divisor) (dh : fixed extra divisor ≤ 9/8)
    (xl : 0 < 4 * fixed extra initialResidual)
    (xh : 4 * fixed extra initialResidual < 2 * fixed extra divisor)
    (j : Nat) (hj : j ≤ limit) :
    representsState extra limit (4 * fixed extra initialResidual) (fixed extra divisor) divisor j
      ((program extra limit initialResidual divisor).lower.stateAt noInputs j) := by
  induction j with
  | zero =>
    refine ⟨?_, ?_, rfl⟩
    · change fixed extra initialResidual = (4 * fixed extra initialResidual) / 4
      grind [Rat.div_def]
    · change (0 : BitVec (width extra limit)).toInt = 0
      simp
  | succ j ih =>
    rw [SequentialCircuit.stateAt_succ, RegisterProgram.step_lower]
    exact step_matches extra limit initialResidual divisor _ dl dh xl xh j hj _ (ih (by omega))

/-- **Source:** Eqs. (10.3)–(10.4), one state per radix-4 digit.
**Definition:** Read the residual and quotient words after the specified number of digit transformations.
**Rationale:** Intermediate words can witness a bound before the final quotient digit is available.
**Formalization:** Evaluate the illustrative harness at the requested digit index, including at initialization. -/
def observe (extra limit : Nat) (initialResidual divisor : BitVec (width extra limit)) (j : Nat) :
    BitVec (width extra limit) × BitVec (width extra limit) :=
  let result := (program extra limit initialResidual divisor).lower.resultAt noInputs j
  (result .here, result (.there .here))

/-- **Source:** Eqs. (10.3)–(10.4) and Lemma 10.7.
**Statement:** The observed words encode the mathematical loop at every digit index through the requested limit.
**Proof:** Induct on the number of digits with `digitStep_refines`.
**Formalization:** The illustrative harness applies the same transformation once per edge. -/
theorem observe_refines (extra limit : Nat)
    (initialResidual divisor : BitVec (width extra limit))
    (dl : 63/64 ≤ fixed extra divisor) (dh : fixed extra divisor ≤ 9/8)
    (xl : 0 < 4 * fixed extra initialResidual)
    (xh : 4 * fixed extra initialResidual < 2 * fixed extra divisor)
    (j : Nat) (hj : j ≤ limit) :
    let x := 4 * fixed extra initialResidual
    let d := fixed extra divisor
    let out := observe extra limit initialResidual divisor j
    fixed extra out.1 = (div4 x d j).remainder ∧
      (div4 x d j).place * (out.2.toInt : Rat) = (div4 x d j).value := by
  have h := state_matches extra limit initialResidual divisor dl dh xl xh j hj
  dsimp only [observe, SequentialCircuit.resultAt]
  obtain ⟨hr, hq, _⟩ := h
  refine ⟨hr, ?_⟩
  change (div4 (4 * fixed extra initialResidual) (fixed extra divisor) j).place *
    (((program extra limit initialResidual divisor).lower.stateAt noInputs j
      (quotientRef (width extra limit))).toInt : Rat) = _
  rw [hq, ← prefix_decodes]

/-- **Source:** Eqs. (10.3)–(10.4), exact reconstruction of the dividend.
**Statement:** The decoded quotient and residual reconstruct the dividend at every supported digit index.
**Proof:** Refine the observed words to the Chapter 10 states and apply the recurrence's representation theorem.
**Formalization:** Decode the signed prefix with the digit place and the residual with the fixed-point scale. -/
theorem observe_represents (extra limit : Nat)
    (initialResidual divisor : BitVec (width extra limit))
    (dl : 63/64 ≤ fixed extra divisor) (dh : fixed extra divisor ≤ 9/8)
    (xl : 0 < 4 * fixed extra initialResidual)
    (xh : 4 * fixed extra initialResidual < 2 * fixed extra divisor)
    (j : Nat) (hj : j ≤ limit) :
    let x := 4 * fixed extra initialResidual
    let d := fixed extra divisor
    let place : Rat := 4 * (1/4)^j
    let out := observe extra limit initialResidual divisor j
    d * (place * (out.2.toInt : Rat)) + place * fixed extra out.1 = x := by
  let x := 4 * fixed extra initialResidual
  let d := fixed extra divisor
  have hplace : (div4 x d j).place = 4 * (1/4)^j := by
    rw [show (1/4 : Rat) = (4 : Rat)⁻¹ by decide +kernel]
    exact divRun_place x 4 d _ j
  obtain ⟨hr, hq⟩ := observe_refines extra limit initialResidual divisor dl dh xl xh j hj
  dsimp only
  rw [← hplace, hr, hq]
  exact divRun_represents x 4 d (by decide) _ j

/-- **Source:** Eq. (10.7) and Lemma 10.7, the signed residual and quotient error bounds.
**Statement:** Every decoded observation in the supported run length satisfies both arithmetic bounds.
**Proof:** Apply the refinement theorem and the Chapter 10 residual and quotient error proofs.
**Formalization:** Multiply the signed prefix by the digit place to obtain the approximate quotient. -/
theorem observe_bounds (extra limit : Nat)
    (initialResidual divisor : BitVec (width extra limit))
    (dl : 63/64 ≤ fixed extra divisor) (dh : fixed extra divisor ≤ 9/8)
    (xl : 0 < 4 * fixed extra initialResidual)
    (xh : 4 * fixed extra initialResidual < 2 * fixed extra divisor)
    (j : Nat) (hj : j ≤ limit) :
    let x := 4 * fixed extra initialResidual
    let d := fixed extra divisor
    let place : Rat := 4 * (1/4)^j
    let out := observe extra limit initialResidual divisor j
    let r := fixed extra out.1
    let q := place * (out.2.toInt : Rat)
    (-(2/3 * d) ≤ r ∧ r ≤ 2/3 * d ∧
      q - (2/3) * place ≤ x/d ∧ x/d ≤ q + (2/3) * place) := by
  let x := 4 * fixed extra initialResidual
  let d := fixed extra divisor
  have hplace : (div4 x d j).place = 4 * (1/4)^j := by
    rw [show (1/4 : Rat) = (4 : Rat)⁻¹ by decide +kernel]
    exact divRun_place x 4 d _ j
  obtain ⟨hr, hq⟩ := observe_refines extra limit initialResidual divisor dl dh xl xh j hj
  change (div4 x d j).place * ((observe extra limit initialResidual divisor j).2.toInt : Rat) =
    (div4 x d j).value at hq
  rw [hplace] at hq
  dsimp only
  rw [hr, hq]
  exact ⟨(div4_run_bound x d dl dh xl xh j).1, (div4_run_bound x d dl dh xl xh j).2,
    div4_error x d dl dh xl xh j⟩

/-- **Source:** Fig. 10.2, a worked radix-4 trace for `x = 7/8` and `d = 1`.
**Statement:** Three digit transformations produce a zero residual and integer quotient prefix fourteen.
**Proof:** Evaluate the illustrative harness with one digit transformation per clock.
**Formalization:** At five fractional bits the initial residual word is seven and the divisor word is thirty-two. -/
example :
    let result := observe 0 3 (BitVec.ofInt _ 7) (BitVec.ofInt _ 32) 3
    result.1.toInt = 0 ∧ result.2.toInt = 14 := by decide

end FormalArithmetic.Model.Radix4
