import FormalArithmetic.Datapath.SquareRoot

/-!
# The truncated square-root digit estimate

A square-root digit depends on which side of a selection threshold the
remainder lies. Waiting for a full subtraction of the two 59-bit
carry-save rows would put that delay in the feedback path for every digit.
Can the selector decide from just the leading bits?

In §20.2, `nextDigit` shifts each row left by two and keeps bits 58 through
50. Subtracting these nine-bit prefixes and discarding the bottom two bits
of the difference produces a seven-bit estimate. An eight-bit subtractor
suffices for the implementation. The low bit of each prefix determines
whether a borrow enters the eight higher places.

The delicate case is equality with a threshold. The omitted tails of the
two shifted rows are each smaller than $2^{50}$. Their difference can have
either sign, so an estimate at the threshold can hide an exact remainder
just below it. In the selector's numerical units that shortfall is less
than $1/32$. Conversely, an estimate strictly below the threshold
guarantees that the exact remainder is below it. The residual bounds keep
the signed prefix away from wraparound, making those comparisons valid.
-/

namespace FormalArithmetic.Datapath.SquareRoot

open FormalArithmetic.Float FormalArithmetic.SRT

private def high9 (row : BitVec 59) : BitVec 9 := (4*row).extractLsb' 50 9

private def sb8 (a b : BitVec 9) : BitVec 8 :=
  a.extractLsb' 1 8 + ~~~(b.extractLsb' 1 8) +
    (if a.getLsbD 0 || !b.getLsbD 0 then 1 else 0)

private theorem sb8_eq (a b : BitVec 9) :
    sb8 a b = (a-b).extractLsb' 1 8 := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  change a.toNat < 512 at ha
  change b.toNat < 512 at hb
  have aq : a.toNat / 2 < 256 := by omega
  have bq : b.toNat / 2 < 256 := by omega
  simp only [sb8, BitVec.toNat_add, BitVec.toNat_not,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub, BitVec.getLsbD]
  simp only [Nat.reducePow, Nat.testBit_zero]
  rw [Nat.mod_eq_of_lt aq, Nat.mod_eq_of_lt bq]
  rcases Nat.mod_two_eq_zero_or_one a.toNat with aeven | aodd <;>
    rcases Nat.mod_two_eq_zero_or_one b.toNat with beven | bodd
  all_goals simp_all <;> omega

private theorem slice_slice (a : BitVec 9) :
    (a.extractLsb' 1 8).extractLsb' 1 7 = a.extractLsb' 2 7 := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  change a.toNat < 512 at ha
  have small : a.toNat / 2 < 256 := by omega
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  rw [Nat.mod_eq_of_lt small]
  omega

private theorem signed_slice (v : BitVec 9) :
    (v.extractLsb' 2 7).toInt = v.toInt / 4 := by
  rw [BitVec.toInt_extractLsb', BitVec.toInt_eq_toNat_bmod, Nat.shiftRight_eq_div_pow]
  simp only [Nat.reducePow, Int.natCast_ediv, Int.bmod_def]
  split <;> split <;> omega

/-- **Source:** Russinoff §20.2, the `nextDigit` RAC function and Lemma 20.4(b).
**Definition:** Produce the signed seven-bit estimate from the two high prefixes.
**Rationale:** The carry input is false only when the positive prefix has low
bit zero and the negative prefix has low bit one.
**Formalization:** The final slice takes bits 7 through 1 of the eight-bit sum. -/
def estimate7 (rows : RemainderRows) : BitVec 7 :=
  (sb8 (high9 rows.positive) (high9 rows.negative)).extractLsb' 1 7

/-- **Source:** Russinoff §20.2, Lemma 20.4(b).
**Statement:** The seven-bit estimate is the floor of one fourth of the
signed difference of the nine-bit prefixes.
**Proof:** Establish the one-bit borrow rule for the eight-bit adder, compose
the slices, and interpret the seven-bit word as a signed integer.
**Formalization:** The floor uses Euclidean division, including for negative differences. -/
theorem estimate7_correct (rows : RemainderRows) :
    (estimate7 rows).toInt = (high9 rows.positive - high9 rows.negative).toInt / 4 := by
  rw [estimate7, sb8_eq, slice_slice, signed_slice]

/-- **Source:** Russinoff §20.2, Lemma 20.4(b).
**Definition:** Convert the estimate to the integer units used by the table.
**Rationale:** The ACL2 comparator accepts eighths and the Lean table uses thirty-seconds.
**Formalization:** A signed seven-bit estimate times four always fits in nine bits. -/
def estimateWord (rows : RemainderRows) : Estimate :=
  BitVec.ofInt 9 (4*(estimate7 rows).toInt)

private theorem estimateWord_signed (rows : RemainderRows) :
    (estimateWord rows).toInt = 4*(estimate7 rows).toInt := by
  have lo := BitVec.le_toInt (estimate7 rows)
  have hi := BitVec.toInt_lt (x := estimate7 rows)
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

private theorem shifted_signed (rows : RemainderRows)
    (lo : -2^58 ≤ 4*(rows.positive-rows.negative).toInt)
    (hi : 4*(rows.positive-rows.negative).toInt < 2^58) :
    (4*rows.positive-4*rows.negative).toInt = 4*(rows.positive-rows.negative).toInt := by
  rw [← BitVec.mul_sub, BitVec.toInt_mul]
  change (4*(rows.positive-rows.negative).toInt).bmod (2^59) = _
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem signed_difference {w : Nat} (a b : BitVec w) :
    (a-b).toInt = ((a.toNat : Int)-(b.toNat : Int)).bmod (2^w) := by
  rw [BitVec.toInt_sub, BitVec.toInt_eq_toNat_bmod, BitVec.toInt_eq_toNat_bmod, ← Int.sub_bmod]

private theorem hi_prefix (a : BitVec 59) :
    ((a.extractLsb' 50 9).toNat : Int) = (a.toNat : Int) / 2^50 := by
  have bound := a.isLt
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega), Int.natCast_ediv, Int.natCast_pow]
  rfl

private theorem prefix_error (p n : BitVec 59)
    (lo : -(255*2^50) < (p-n).toInt) (hi : (p-n).toInt < 255*2^50) :
    let x := (p-n).toInt
    let y := (p.extractLsb' 50 9 - n.extractLsb' 50 9).toInt
    2^50*y-2^50 < x ∧ x < 2^50*y+2^50 := by
  let y := (p.extractLsb' 50 9 - n.extractLsb' 50 9).toInt
  let d := (p.toNat : Int) / 2^50 - (n.toNat : Int) / 2^50
  let low := (p.toNat : Int) % 2^50 - (n.toNat : Int) % 2^50
  have ymod : y = d.bmod 512 := by
    dsimp only [y,d]
    rw [signed_difference, hi_prefix, hi_prefix]
  have dcon := Int.bmod_add_bdiv d 512
  change d.bmod 512 + 512 * d.bdiv 512 = d at dcon
  rw [← ymod] at dcon
  have pSplit := Int.mul_ediv_add_emod (p.toNat : Int) ((2 : Int)^50)
  have nSplit := Int.mul_ediv_add_emod (n.toNat : Int) ((2 : Int)^50)
  have splitEq : (p.toNat : Int)-(n.toNat : Int) =
      2^50*y + low + (2^59 : Int) * d.bdiv 512 := by
    dsimp [d, low] at pSplit nSplit dcon ⊢
    omega
  have relation : (p-n).toInt = (2^50*y+low).bmod (2^59) := by
    rw [signed_difference, splitEq]
    exact Int.add_mul_bmod_self_left _ _ _
  have lowBound : -(2^50 : Int) < low ∧ low < (2^50 : Int) := by
    dsimp [low]
    omega
  have yl : -256 ≤ y := BitVec.le_toInt _
  have yh : y < 256 := BitVec.toInt_lt
  change 2^50*y-2^50 < (p-n).toInt ∧ (p-n).toInt < 2^50*y+2^50
  rw [relation] at lo hi ⊢
  simp only [Int.bmod_def, Nat.reducePow] at lo hi ⊢
  split at lo <;> split at hi <;> split <;> omega

/-- **Source:** Russinoff §20.2, Lemma 20.4(b).
**Statement:** The actual narrow estimate has the directed comparison
guarantees needed by the radix-four selector.
**Proof:** The signed prefix difference is within one estimate unit of the
true difference. The stored thresholds are multiples of four in table
units, so the final floor cannot move a comparison across a threshold.
**Formalization:** The hypotheses bound the exact shifted difference on
the signed 59-bit grid before the small adder discards low bits. -/
theorem estimateWord_comparisons (rows : RemainderRows)
    (lo : -(255*2^50) < 4*(rows.positive-rows.negative).toInt)
    (hi : 4*(rows.positive-rows.negative).toInt < 255*2^50)
    (m : Int) :
    (4*m ≤ (estimateWord rows).toInt →
      (4*m-1)*2^50 < 4*(rows.positive-rows.negative).toInt) ∧
    (¬4*m ≤ (estimateWord rows).toInt →
      4*(rows.positive-rows.negative).toInt < (4*m)*2^50) := by
  have exactShift := shifted_signed rows (by omega) (by omega)
  have err := prefix_error (4*rows.positive) (4*rows.negative)
    (by rw [exactShift]; exact lo) (by rw [exactShift]; exact hi)
  change (_ ∧ _) at err
  rw [exactShift] at err
  rw [estimateWord_signed, estimate7_correct]
  unfold high9
  constructor <;> omega


private theorem scaled_remainder (rows : RemainderRows) :
    ((4*(rows.positive-rows.negative).toInt : Int) : Rat) =
      ((2^50 : Int) : Rat) * (128 * rows.decode) := by
  have c : ((2^50 : Int) : Rat) * 128 * binaryScale (-55) = 4 := by decide +kernel
  simp only [Rat.intCast_mul, Rat.intCast_ofNat, RemainderRows.decode]
  conv => lhs; rw [← c]
  grind only

private theorem root4Threshold_factor (row : Fin 9) (j col : Nat) :
    ∃ m : Int, root4Threshold row j col = 4*m := by
  unfold root4Threshold
  exact ⟨_, rfl⟩

/-- **Source:** Russinoff §20.2, Lemma 20.4(b).
**Statement:** Decoding the redundant rows transfers their directed comparison
guarantees to every threshold in the saved row.
**Proof:** Express the exact shifted remainder in units of the omitted slice
and use the fact that every table entry is a multiple of four.
**Formalization:** The quadratic residual bound, the root range and the place
after setup keep the shifted signed difference inside the no-wrap interval. -/
theorem estimateWord_estimateOK (rows : RemainderRows) (j : Nat) (s : Registers)
    (decode : rows.decode = s.arithmetic.remainder) (bound : RootBound (2/3) s.arithmetic)
    (qhi : s.arithmetic.value ≤ 1) (ulo : 0 ≤ s.arithmetic.place)
    (uhi : s.arithmetic.place ≤ 1/4) :
    Root4EstimateOK s.row j s.arithmetic (estimateWord rows).toInt := by
  have scaled := scaled_remainder rows
  rw [decode] at scaled
  have M : 0 < ((2^50 : Int) : Rat) := by decide +kernel
  have lo : -(255*2^50) < 4*(rows.positive-rows.negative).toInt := by
    apply Rat.intCast_lt_intCast.mp
    rw [scaled, Rat.intCast_neg, Rat.intCast_mul, Rat.intCast_ofNat]
    have lower := bound.1
    change -(2*(2/3)*s.arithmetic.value) + (2/3)^2*s.arithmetic.place ≤ s.arithmetic.remainder at lower
    have scaledLo : (-255 : Rat) < 128*s.arithmetic.remainder := by grind
    have h := (Rat.mul_lt_mul_right M).mpr scaledLo
    grind only
  have hi : 4*(rows.positive-rows.negative).toInt < 255*2^50 := by
    apply Rat.intCast_lt_intCast.mp
    rw [scaled, Rat.intCast_mul, Rat.intCast_ofNat]
    have upper := bound.2
    change s.arithmetic.remainder ≤ 2*(2/3)*s.arithmetic.value + (2/3)^2*s.arithmetic.place at upper
    have scaledHi : 128*s.arithmetic.remainder < (255 : Rat) := by grind
    have h := (Rat.mul_lt_mul_right M).mpr scaledHi
    grind only
  constructor
  · intro i _ hit
    obtain ⟨m, hf⟩ := root4Threshold_factor s.row j i
    rw [hf] at hit ⊢
    have h := Rat.intCast_lt_intCast.mpr ((estimateWord_comparisons rows lo hi m).1 hit)
    rw [scaled, Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_ofNat] at h
    apply Rat.le_of_lt
    apply (Rat.mul_lt_mul_right M).mp
    grind only
  · intro i _ missed
    obtain ⟨m, hf⟩ := root4Threshold_factor s.row j i
    rw [hf] at missed ⊢
    have h := Rat.intCast_lt_intCast.mpr ((estimateWord_comparisons rows lo hi m).2 (by omega))
    rw [scaled, Rat.intCast_mul] at h
    apply (Rat.mul_lt_mul_right M).mp
    grind only

/-- **Source:** Russinoff §20.2, Lemma 20.4(b).
**Statement:** The truncated estimator satisfies the nonstrict admissibility
conditions of the generic radix-four step.
**Proof:** Weaken its strict miss guarantee to the required nonstrict inequality.
**Formalization:** No new condition is imposed on the remainder rows. -/
theorem estimateWord_accurate (rows : RemainderRows) (j : Nat) (s : Registers)
    (decode : rows.decode = s.arithmetic.remainder) (bound : RootBound (2/3) s.arithmetic)
    (qhi : s.arithmetic.value ≤ 1) (ulo : 0 ≤ s.arithmetic.place)
    (uhi : s.arithmetic.place ≤ 1/4) :
    Accurate j s (estimateWord rows).toInt := by
  obtain ⟨hit,miss⟩ := estimateWord_estimateOK rows j s decode bound qhi ulo uhi
  exact ⟨hit,fun i lt failed => Rat.le_of_lt (miss i lt (by omega))⟩

/-- **Source:** Russinoff §20.2, Lemma 20.4(b–d).
**Statement:** A decision from the implemented truncated estimate preserves the
quadratic residual bound under the row and decoding invariants.
**Proof:** Build the directed estimate comparison proof and invoke the selector theorem.
**Formalization:** Both the setup and the iterative clocks can observe the new digit state. -/
theorem truncatedDigit_bound (rows : RemainderRows) (j : Nat) (s : Registers)
    (decode : rows.decode = s.arithmetic.remainder) (row : Root4RowValid s.row j s.arithmetic)
    (bound : RootBound (2/3) s.arithmetic) (qhi : s.arithmetic.value ≤ 1)
    (ulo : 0 ≤ s.arithmetic.place) (uhi : s.arithmetic.place ≤ 1/4) :
    RootBound (2/3) (stepWithWordEstimate j s (estimateWord rows)).arithmetic :=
  stepWithWordEstimate_bound j s _ row bound (estimateWord_accurate rows j s decode bound qhi ulo uhi)

end FormalArithmetic.Datapath.SquareRoot
