import FormalArithmetic.Datapath.SquareRootRounding

/-!
# Precision-aligned remainder registers

How can one selector read the same bit positions for binary16, binary32 and
binary64 square roots? Each format places the leading end of its remainder
in the same 59-bit layout. It is the *bottom* of the active region that moves.
For binary16, bit 42 is the lowest active column and the 42 lower bits are
zero. Binary32 reaches down to bit 29, and binary64 uses the entire row.

Keeping just the active part makes a correction of one in its lowest
column an ordinary integer increment for every format. Appending the low
zero bits recovers the rows seen by the estimator. Their signed difference,
with the appropriate binary weight, recovers the numerical residual.

The root prefix has a different scale. Its unit shrinks by four with each
new digit. The prefix and its predecessor are integers on that digit's
grid. Within the format's digit budget, translating the corresponding
remainder correction to the fixed register scale gives an integer the
feedback compressor can add. The residual bound ensures that the signed
word after the update still decodes to the intended value.
-/

namespace FormalArithmetic.Datapath.SquareRoot

open FormalArithmetic.Float FormalArithmetic.SRT

/-- **Source:** Russinoff §20.2, Lemma 20.4 and RAC `nextRem`.
**Definition:** Number of active bits in either remainder row.
**Rationale:** The total layout is 59 bits and bits below the active region
are zero in both rows.
**Formalization:** Each precision uses its significand width and six additional bits. -/
def activeWidth (fmt : ISA.Arm.Precision) : Nat := fmt.format.precision + 6

private def remainderExponent (fmt : ISA.Arm.Precision) : Nat := fmt.format.precision + 2
private def lowPad (fmt : ISA.Arm.Precision) : Nat := 53-fmt.format.precision
private def radixPlace (j : Nat) : Rat := (1/4)^j

/-- **Source:** Russinoff §20.2, Lemma 20.4(e,f).
**Definition:** The root prefix, table row, and two active remainder words
at a digit boundary.
**Rationale:** The predecessor is one unit below the root prefix and can be
computed in parallel from the same digit.
**Formalization:** Root prefixes use signed integers with a digit-indexed binary point. -/
structure WordState (fmt : ISA.Arm.Precision) where
  root : Int
  row : Fin 9
  positive : BitVec (activeWidth fmt)
  negative : BitVec (activeWidth fmt)

private def expand (fmt : ISA.Arm.Precision) (w : BitVec (activeWidth fmt)) : BitVec 59 :=
  (w ++ (0 : BitVec (lowPad fmt))).cast (by cases fmt <;> decide)

/-- **Source:** Russinoff §20.2, Lemma 20.4(f).
**Definition:** Restore the 59-bit row layout exposed at the selector.
**Rationale:** The estimate adder uses the same high-bit positions for all formats.
**Formalization:** Append zero bits below the active remainder bits. -/
def WordState.rows {fmt : ISA.Arm.Precision} (s : WordState fmt) : RemainderRows :=
  ⟨expand fmt s.positive, expand fmt s.negative⟩

private def residual {fmt : ISA.Arm.Precision} (s : WordState fmt) : Rat :=
  ((s.positive-s.negative).toInt : Rat) * binaryScale (-(remainderExponent fmt : Int))

/-- **Source:** Russinoff §20.2, Lemma 20.4.
**Definition:** Interpret a word-state observation as the numerical root
recurrence state and its table row.
**Rationale:** Decode the compact rows using the binary point for the format.
**Formalization:** The root binary point advances with the current digit count. -/
def WordState.observe {fmt : ISA.Arm.Precision} (s : WordState fmt) (j : Nat) : Registers :=
  ⟨⟨(s.root : Rat)*radixPlace j, radixPlace j, residual s⟩,s.row⟩

private theorem append_sub {w : Nat} (a b : BitVec w) (n : Nat) :
    (a ++ (0 : BitVec n)) - (b ++ (0 : BitVec n)) = (a-b) ++ (0 : BitVec n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_append_eq_mul_add,
    show (0 : BitVec n).toNat = 0 by simp [BitVec.toNat_ofNat], Nat.add_zero]
  rw [Nat.pow_add, ← Nat.sub_mul, ← Nat.add_mul, Nat.mul_mod_mul_right]

private theorem rows_decode {fmt : ISA.Arm.Precision} (s : WordState fmt) :
    s.rows.decode = residual s := by
  have diff : s.rows.positive-s.rows.negative = expand fmt (s.positive-s.negative) := by
    cases fmt <;> exact append_sub s.positive s.negative _
  have eq : (expand fmt (s.positive-s.negative)).toInt =
      (2 : Int)^lowPad fmt * (s.positive-s.negative).toInt := by
    cases fmt <;> exact BitVec.toInt_append_zero
  unfold RemainderRows.decode residual
  rw [diff,eq,Rat.intCast_mul]
  have factor : (((2 : Int)^lowPad fmt : Int) : Rat)*binaryScale (-55) =
      binaryScale (-(remainderExponent fmt : Int)) := by cases fmt <;> decide +kernel
  rw [Rat.mul_comm _ ((s.positive-s.negative).toInt : Rat),Rat.mul_assoc,factor]

private def correctionFor (fmt : ISA.Arm.Precision) (j : Nat) (q d : Int) : Int :=
  -d * (2*q*2^(remainderExponent fmt-2*j) + d*2^(remainderExponent fmt-2*(j+1)))

private theorem weight_cancel (a b : Nat) (h : b ≤ a) :
    (((2 : Int)^(a-b) : Int) : Rat)*binaryScale (-(a : Int)) = binaryScale (-(b : Int)) := by
  have power : (((2 : Int)^(a-b) : Int) : Rat) = binaryScale ((a-b : Nat) : Int) := by
    rw [Rat.intCast_pow,binaryScale,Rat.zpow_natCast]
    rfl
  rw [power,← binaryScale_add]
  congr 1
  omega

private theorem place_binary (j : Nat) : radixPlace j = binaryScale (-((2*j : Nat) : Int)) := by
  unfold radixPlace
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [Rat.pow_succ, ih,show -((2*(j+1) : Nat) : Int) = -((2*j : Nat) : Int)+(-2) by omega,
      binaryScale_add, show binaryScale (-2) = (1/4 : Rat) by decide +kernel]

private theorem correctionFor_value (fmt : ISA.Arm.Precision) (j : Nat) (q d : Int)
    (fits : 2*(j+1) ≤ remainderExponent fmt) :
    (correctionFor fmt j q d : Rat) * binaryScale (-(remainderExponent fmt : Int)) =
      -(d : Rat)*(2*(q : Rat)*radixPlace j + (d : Rat)*radixPlace (j+1)) := by
  have w₁ := weight_cancel (remainderExponent fmt) (2*j) (by omega)
  have w₂ := weight_cancel (remainderExponent fmt) (2*(j+1)) fits
  simp only [correctionFor,Rat.intCast_mul,Rat.intCast_add,Rat.intCast_neg,Rat.intCast_ofNat]
  rw [place_binary,place_binary]
  grind only

/-- **Source:** Russinoff §20.1, normalized radicand.
**Definition:** Interpret the normalized input coefficient on the exact dyadic grid.
**Rationale:** Its binary point can accommodate either exponent parity.
**Formalization:** The denominator has two more binary places than format precision. -/
def radicand (fmt : ISA.Arm.Precision) (coefficient : Int) : Rat :=
  (coefficient : Rat) * binaryScale (-(remainderExponent fmt : Int))

private theorem radixPlace_next (j : Nat) : radixPlace (j+1) = radixPlace j / 4 := by
  unfold radixPlace
  rw [Rat.pow_succ]
  grind only

private def wordInit (fmt : ISA.Arm.Precision) (coefficient : Int) : WordState fmt :=
  let x := radicand fmt coefficient
  let d := root4Digit 8 0 (128*(x-1)).floor
  let p := 4*(coefficient-2^(remainderExponent fmt))
  let n := -correctionFor fmt 0 1 d
  ⟨4+d,root4NextRow 8 0 d,BitVec.ofInt _ p,BitVec.ofInt _ n⟩

private def wordDecision (j : Nat) (row : Fin 9) (estimate : Estimate) : Int :=
  let inputs : FormalArithmetic.Model.Env [.word 9] :=
    FormalArithmetic.Model.Env.push estimate FormalArithmetic.Model.Env.empty
  ((selector row j).lower.eval inputs).toInt

private theorem wordDecision_eq (j : Nat) (row : Fin 9) (estimate : Estimate) :
    wordDecision j row estimate = root4Digit row j estimate.toInt :=
  selector_correct row j estimate

private def wordStep {fmt : ISA.Arm.Precision} (j : Nat) (s : WordState fmt) : WordState fmt :=
  let d := wordDecision j s.row (estimateWord s.rows)
  let correction := BitVec.ofInt (activeWidth fmt) (correctionFor fmt j s.root d)
  let r := if d=0 then (4*s.positive,4*s.negative)
    else carrySaveUpdate s.positive s.negative correction (decide (0<d))
  ⟨(appendRootDigit s.root (s.root-1) d).1, root4NextRow s.row j d, r.1, r.2⟩

private theorem wordStep_diff {fmt : ISA.Arm.Precision} (j : Nat) (s : WordState fmt) :
    let next := wordStep j s
    let d := root4Digit s.row j (estimateWord s.rows).toInt
    next.positive-next.negative =
      BitVec.ofInt _ (4*(s.positive-s.negative).toInt + correctionFor fmt j s.root d) := by
  let d := root4Digit s.row j (estimateWord s.rows).toInt
  let correction := correctionFor fmt j s.root d
  change (wordStep j s).positive-(wordStep j s).negative = _
  have result : (wordStep j s).positive-(wordStep j s).negative =
      4*(s.positive-s.negative) + BitVec.ofInt (activeWidth fmt) correction := by
    let x : BitVec (activeWidth fmt) × BitVec (activeWidth fmt) :=
      if d=0 then (4*s.positive,4*s.negative)
      else carrySaveUpdate s.positive s.negative (BitVec.ofInt _ correction) (decide (0<d))
    dsimp only [wordStep]
    rw [wordDecision_eq]
    change x.1-x.2 = _
    by_cases zero : d=0
    · simp only [x,zero,ite_true]
      rw [BitVec.mul_sub]
      simp [correction,correctionFor,zero]
    · simp only [x,zero,ite_false]
      exact carrySaveUpdate_correct _ _ _ _
  rw [result,BitVec.ofInt_add,BitVec.ofInt_mul,BitVec.ofInt_toInt]
  rfl

private theorem signed_encode_residual (fmt : ISA.Arm.Precision) (z : Int)
    (lower : -2 < (z : Rat)*binaryScale (-(remainderExponent fmt : Int)))
    (upper : (z : Rat)*binaryScale (-(remainderExponent fmt : Int)) < 2) :
    (BitVec.ofInt (activeWidth fmt) z).toInt = z := by
  have wordPos : 0 < activeWidth fmt := by cases fmt <;> decide
  have step := binaryScale_pos (-(remainderExponent fmt : Int))
  have bound : (((2 : Int)^(activeWidth fmt-1) : Int) : Rat) *
      binaryScale (-(remainderExponent fmt : Int)) = 8 := by cases fmt <;> decide +kernel
  apply BitVec.toInt_ofInt_eq_self wordPos
  · apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_neg]
    apply Rat.le_of_lt
    apply (Rat.mul_lt_mul_right step).mp
    rw [Rat.neg_mul,bound]
    grind only
  · apply Rat.intCast_lt_intCast.mp
    apply (Rat.mul_lt_mul_right step).mp
    rw [bound]
    grind only

private theorem remainder_abs_bound (s : State) (B : RootBound (2/3) s)
    (qhi : s.value ≤ 1) (ul : 0 ≤ s.place) (uh : s.place ≤ 1/4) :
    -2 < s.remainder ∧ s.remainder < 2 := by
  obtain ⟨a,b⟩ := B
  grind [RootBound]

private theorem root4Digit_range (row : Fin 9) (j : Nat) (estimate : Int) :
    -2 ≤ root4Digit row j estimate ∧ root4Digit row j estimate ≤ 2 := by
  have h := selectIndex_le (root4Threshold row j) estimate 4
  unfold root4Digit
  omega

private theorem posPlace (j : Nat) : 0 < radixPlace j := by
  rw [place_binary]
  exact binaryScale_pos _

private theorem boundPlace (j : Nat) (h : 0 < j) : radixPlace j ≤ 1/4 := by
  rw [place_binary, ← show binaryScale (-2) = (1/4 : Rat) from by decide +kernel]
  exact binaryScale_le _ _ (by omega)

private theorem wordInit_reachable (fmt : ISA.Arm.Precision) (coefficient : Int)
    (lo : 1/4 ≤ radicand fmt coefficient) (hi : radicand fmt coefficient < 1) :
    let s := (wordInit fmt coefficient).observe 1
    Root4Reachable (radicand fmt coefficient) 1 s.row s.arithmetic := by
  let x := radicand fmt coefficient
  let d := root4Digit 8 0 (128*(x-1)).floor
  have qStep : root4 x 1 = rootStep 4 (rootInit x) d := root4_step x 0
  have rStep : root4Row x 1 = root4NextRow 8 0 d := root4_row_succ x 0
  have decoded : ((wordInit fmt coefficient).observe 1).arithmetic = root4 x 1 := by
    let p := 4*(coefficient-2^(remainderExponent fmt))
    let c := correctionFor fmt 0 1 d
    let step := binaryScale (-(remainderExponent fmt : Int))
    have pq : (p : Rat)*step = 4*(x-1) := by
      have w := weight_cancel (remainderExponent fmt) 0 (by omega)
      rw [Nat.sub_zero] at w
      have W : (((2 : Int)^remainderExponent fmt : Int) : Rat)*step = 1 := w
      dsimp [p,x,radicand]
      simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat]
      grind only
    have ca : (c : Rat)*step = -(d : Rat)*(2+(d : Rat)/4) := by
      have h := correctionFor_value fmt 0 1 d (by cases fmt <;> decide)
      have u₀ : radixPlace 0 = 1 := by decide +kernel
      have u₁ : radixPlace 1 = (1/4 : Rat) := by decide +kernel
      simp only [u₀,u₁,Rat.intCast_one,Rat.mul_one] at h
      grind only
    have arith : ((p+c : Int) : Rat)*step = (root4 x 1).remainder := by
      rw [Rat.intCast_add,qStep]
      simp only [rootStep,rootInit]
      grind only
    have B := root4_run_bound x lo hi 1
    have U : (root4 x 1).place = (1/4 : Rat) := by rw [root4_place]; decide +kernel
    have V := remainder_abs_bound (root4 x 1) B.1 B.2.2
      (by rw [U]; decide +kernel) (by rw [U]; exact Rat.le_refl)
    have encode := signed_encode_residual fmt (p+c) (by rw [arith]; exact V.1)
      (by rw [arith]; exact V.2)
    rw [qStep]
    change State.mk (((4+d : Int) : Rat)*radixPlace 1) (radixPlace 1)
      (((BitVec.ofInt (activeWidth fmt) p - BitVec.ofInt _ (-c)).toInt : Rat)*step) = _
    rw [State.mk.injEq]
    refine ⟨?_,?_,?_⟩
    · have u₁ : radixPlace 1 = (1/4 : Rat) := by decide +kernel
      simp only [rootStep,rootInit,u₁,Rat.intCast_add,Rat.intCast_ofNat]
      grind only
    · change radixPlace 1 = (1 : Rat)/4
      decide +kernel
    · rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, Int.neg_neg, ← BitVec.ofInt_add, encode, arith, qStep]
  dsimp only
  rw [decoded]
  change Root4Reachable x 1 (root4NextRow 8 0 d) (root4 x 1)
  rw [← rStep]
  exact .first


private theorem wordStep_reachable {fmt : ISA.Arm.Precision} (x : Rat)
    (lo : 1/4 ≤ x) (hi : x < 1) (j : Nat) (nonzero : 0 < j) (budget : j < digitBudget fmt)
    (s : WordState fmt) (prev : Root4Reachable x j s.row (s.observe j).arithmetic) :
    let next := wordStep j s
    Root4Reachable x (j+1) next.row (next.observe (j+1)).arithmetic := by
  let r := s.observe j
  let e := (estimateWord s.rows).toInt
  let d := root4Digit r.row j e
  let t := rootStep 4 r.arithmetic d
  let out := wordStep j s
  have h := root4_reachable_invariant x lo hi prev
  have acc : Root4EstimateOK r.row j r.arithmetic e :=
    estimateWord_estimateOK s.rows j r (rows_decode s) h.1 h.2.2.1
      (Rat.le_of_lt (posPlace j)) (boundPlace j nonzero)
  have tReach : Root4Reachable x (j+1) out.row t := by
    change Root4Reachable x (j+1)
      (root4NextRow s.row j (wordDecision j s.row (estimateWord s.rows))) t
    rw [wordDecision_eq]
    exact Root4Reachable.next e nonzero prev acc
  have tInv := root4_reachable_invariant x lo hi tReach
  have P : t.place = radixPlace (j+1) := (root4_reachable_decodes tReach).1
  have R := remainder_abs_bound t tInv.1 tInv.2.2.1 (by rw [P]; exact Rat.le_of_lt (posPlace _))
    (by rw [P]; exact boundPlace _ (by omega))
  let z := 4*(s.positive-s.negative).toInt + correctionFor fmt j s.root d
  let step := binaryScale (-(remainderExponent fmt : Int))
  have fits : 2*(j+1) ≤ remainderExponent fmt := by
    cases fmt <;> change j < _ at budget <;>
      simp only [digitBudget] at budget <;>
      first | change _ ≤ 13 | change _ ≤ 26 | change _ ≤ 55
    all_goals omega
  have common := correctionFor_value fmt j s.root d fits
  have val : (z : Rat)*step = t.remainder := by
    dsimp only [z,t,r,WordState.observe,rootStep]
    simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat]
    unfold residual
    rw [← radixPlace_next j]
    grind only
  have encode := signed_encode_residual fmt z (by rw [val]; exact R.1) (by rw [val]; exact R.2)
  have arithmetic : (out.observe (j+1)).arithmetic = t := by
    change State.mk ((out.root : Rat)*radixPlace (j+1)) (radixPlace (j+1)) (residual out) = _
    have hd := root4Digit_range r.row j e
    have rootEq : out.root = 4*s.root+d := by
      change (appendRootDigit s.root (s.root-1) (wordDecision j s.row (estimateWord s.rows))).1 = _
      rw [wordDecision_eq]
      change (appendRootDigit s.root (s.root-1) d).1 = _
      rw [appendRootDigit_correct _ _ hd.1 hd.2]
    have res : residual out = t.remainder := by
      change ((out.positive-out.negative).toInt : Rat)*step = _
      rw [wordStep_diff j s]
      change ((BitVec.ofInt (activeWidth fmt) z).toInt : Rat)*step = _
      rw [encode]
      exact val
    change _ = State.mk t.value t.place t.remainder
    rw [State.mk.injEq]
    refine ⟨?_,P.symm,res⟩
    rw [rootEq,radixPlace_next]
    simp only [t,r,WordState.observe,rootStep,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat]
    grind only
  dsimp only
  rw [arithmetic]
  exact tReach

/-- **Source:** Russinoff §20.2, firstIter and nextRem.
**Definition:** Observe the word registers after setup and a requested
number of iterative digit updates.
**Rationale:** The same narrow estimate circuit is used for both halves of
an iterative clock.
**Formalization:** The index counts digits after the fixed setup. The validity
theorem applies through the configured format budget. -/
def wordsAfterSetup (fmt : ISA.Arm.Precision) (coefficient : Int) : Nat → WordState fmt
  | 0 => wordInit fmt coefficient
  | n+1 => wordStep (n+1) (wordsAfterSetup fmt coefficient n)

/-- **Source:** Russinoff §20.2, Lemma 20.4.
**Statement:** Every digit boundary of the truncated word loop satisfies the
certified radix-four reachability relation for the normalized input.
**Proof:** Decode the exact setup rows, then use the truncated estimator and the
aligned carry-save update at each successive boundary.
**Formalization:** The theorem includes every internal digit boundary of each RTL clock. -/
theorem wordsAfterSetup_reachable (fmt : ISA.Arm.Precision) (coefficient : Int)
    (lo : 1/4 ≤ radicand fmt coefficient) (hi : radicand fmt coefficient < 1)
    (n : Nat) (budget : n+1 ≤ digitBudget fmt) :
    let r := (wordsAfterSetup fmt coefficient n).observe (n+1)
    Root4Reachable (radicand fmt coefficient) (n+1) r.row r.arithmetic := by
  induction n with
  | zero => exact wordInit_reachable fmt coefficient lo hi
  | succ n ih =>
    exact wordStep_reachable _ lo hi (n+1) (by omega) (by omega) _
      (ih (by omega))

/-- **Source:** Russinoff §20.2, the two-digit iterative clock.
**Definition:** Read both the completed digit count and the word registers
at the end of a clock. Observation zero is the end of setup.
**Rationale:** A clock advances two decisions unless only one remains.
**Formalization:** The final state holds after the format's digit budget. -/
def wordsAtClock (fmt : ISA.Arm.Precision) (coefficient : Int) (clock : Nat) :
    Nat × WordState fmt :=
  let completed := min (digitBudget fmt) (2*clock+1)
  (completed,wordsAfterSetup fmt coefficient (completed-1))

/-- **Source:** Russinoff §20.2, Lemma 20.4.
**Statement:** Each clock observes a reachable word state and its completed digit count.
**Proof:** The capped clock count selects a certified boundary of the word loop.
**Formalization:** Binary16's final one-digit clock and the terminal hold use the same equation. -/
theorem wordsAtClock_reachable (fmt : ISA.Arm.Precision) (coefficient : Int)
    (lo : 1/4 ≤ radicand fmt coefficient) (hi : radicand fmt coefficient < 1) (clock : Nat) :
    let (j,words) := wordsAtClock fmt coefficient clock
    let observe := words.observe j
    Root4Reachable (radicand fmt coefficient) j observe.row observe.arithmetic := by
  let j := min (digitBudget fmt) (2*clock+1)
  have budget : 0 < digitBudget fmt := by cases fmt <;> decide
  have one : j-1+1=j := by dsimp [j]; omega
  have h := wordsAfterSetup_reachable fmt coefficient lo hi (j-1)
    (by dsimp [j]; omega)
  dsimp only at h
  rw [one] at h
  exact h

/-- **Source:** Russinoff §§20.1–20.3.
**Definition:** Execute the finite positive square root on a normalized
dyadic coefficient.
**Rationale:** Use the configured number of digit decisions and the precision-specific
guard and sticky path at the final boundary.
**Formalization:** The result contains the rounded normalized root and the inexact bit. -/
def finishWords (fmt : ISA.Arm.Precision) (mode : RoundingMode) (coefficient : Int) : Rounded :=
  let r := wordsAfterSetup fmt coefficient (digitBudget fmt-1)
  let rem := (r.positive-r.negative).toInt
  let out := computeQ fmt r.root (decide (rem<0)) (decide (rem≠0))
  roundComputed mode (binaryScale (-(fmt.format.precision : Int))) out.1 out.2.1 out.2.2

/-- **Source:** Russinoff §20.3, Lemmas 20.9–20.11.
**Statement:** The whole normalized word datapath, from exact setup through
truncated iteration and rounded output, agrees with the guarded odd-root
reference at the requested precision.
**Proof:** Observe the last word-state boundary and apply the finite-format
rounding theorem. Signed decoding gives the same zero and sign comparisons
as the carry-save row difference.
**Formalization:** The input coefficient is interpreted on the format-specific
dyadic grid. -/
theorem finishWords_correct (fmt : ISA.Arm.Precision) (mode : RoundingMode) (coefficient : Int)
    (lo : 1/4 ≤ radicand fmt coefficient) (hi : radicand fmt coefficient < 1) :
    finishWords fmt mode coefficient =
      roundPrecision mode fmt.format.precision
        (rootApprox (radicand fmt coefficient) (fmt.format.precision+1)) := by
  let x := radicand fmt coefficient
  let n := digitBudget fmt
  let r := wordsAfterSetup fmt coefficient (n-1)
  have yes : n-1+1=n := by cases fmt <;> decide
  have reach := wordsAfterSetup_reachable fmt coefficient lo hi (n-1) (by omega)
  change Root4Reachable x (n-1+1) r.row (r.observe (n-1+1)).arithmetic at reach
  rw [yes] at reach
  have h := computeQ_round_correct fmt mode x lo hi reach r.root rfl
  have st := binaryScale_pos (-(remainderExponent fmt : Int))
  let rem := (r.positive-r.negative).toInt
  have sign : decide ((r.observe n).arithmetic.remainder<0) = decide (rem<0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change (rem : Rat)*binaryScale (-(remainderExponent fmt : Int)) < 0 ↔ _
    rw [Rat.mul_neg_iff_of_pos_right st,Rat.intCast_neg_iff]
  have nonzero : decide ((r.observe n).arithmetic.remainder≠0) = decide (rem≠0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change (rem : Rat)*binaryScale (-(remainderExponent fmt : Int)) ≠ 0 ↔ _
    simp [Rat.mul_eq_zero,Rat.ne_of_gt st]
  dsimp only at h
  rw [sign,nonzero] at h
  change _ = roundPrecision mode fmt.format.precision (rootApprox x (fmt.format.precision+1))
  rw [show finishWords fmt mode coefficient = _ from h]
  apply normalized_root_round_stable _ _ lo hi
  · cases fmt <;> decide
  · omega

end FormalArithmetic.Datapath.SquareRoot
