import FormalArithmetic.Datapath.Radix2
import FormalArithmetic.ISA.Arm

set_option autoImplicit false

/-!
# Exact signed carry-save rows

Two pairs of signed rows can agree in every bit of a fixed-width sum and
still give opposite signs when interpreted as integers. On three bits,
$3+3=6$ and $(-1)+(-1)=-2$ both give the low bits `110`. A final
carry-propagating addition sees the same word in either case. The radix-2
selector reads the two rows separately to estimate the next digit, so its
proof needs their *integer* sum to equal the residual.

Russinoff §21.3 uses an auxiliary 58-bit stage to prove this for the
57-bit feedback circuit. The repair examines the two high bits of each
raw row and makes each extended sign bit agree with the sign that will
survive trimming. It preserves the 58-bit modular sum. The signed ranges
then identify the exact sum in the narrower rows. Only the top three bits
of each old row enter the check for the repair.
-/

namespace FormalArithmetic.Datapath.Radix2

open FormalArithmetic.Model

private def leading (row : BitVec 57) : BitVec 3 := row.extractLsb' 54 3

private def estimateBits (s c : BitVec 3) : BitVec 4 :=
  s.signExtend 4 + c.signExtend 4

private def digitBits (estimate : BitVec 4) : BitVec 2 :=
  if estimate.slt 0 then
    if estimate == -1 then 0 else -1
  else 1

private def rowDigit (s c : BitVec 57) : BitVec 2 :=
  digitBits (estimateBits (leading s) (leading c))

private theorem rowDigit_eq (s c : BitVec 57) :
    rowDigit s c = selector.lower.eval (Env.push s (Env.push c Env.empty)) := by
  rw [Expr.lower_correct]
  rfl

private def repairHigh (digit s c : BitVec 2) : BitVec 2 × BitVec 2 :=
  let mixed := s.getLsbD 0 != c.getLsbD 0
  (if mixed || digit == 1 then 0 else if digit == -1 then -1 else s,
   if mixed || digit == -1 then -1 else if digit == 1 then 0 else c)

private def repairUpperRows (s c : BitVec 3) : BitVec 2 × BitVec 2 :=
  let digit := digitBits (estimateBits s c)
  let multiple : BitVec 3 := if digit == 1 then 6 else if digit == -1 then 1 else 0
  let rows := Add.compress3 s c multiple
  (rows.1.extractLsb' 1 2, rows.2.setWidth 2)

private def HighCertificate (s c : BitVec 3) : Prop :=
  (-5 : BitVec 4).sle (estimateBits s c) → (estimateBits s c).sle 3 →
    let raw := repairUpperRows s c
    let fixed := repairHigh (digitBits (estimateBits s c)) raw.1 raw.2
    fixed.1 + fixed.2 = raw.1 + raw.2 ∧
      fixed.1.getLsbD 1 = fixed.1.getLsbD 0 ∧ fixed.2.getLsbD 1 = fixed.2.getLsbD 0

private instance (s c : BitVec 3) : Decidable (HighCertificate s c) := by
  unfold HighCertificate
  infer_instance

private theorem highFinite : ∀ s c : Fin 8, HighCertificate (BitVec.ofFin s) (BitVec.ofFin c) := by
  decide +kernel

private theorem highCertificate (s c : BitVec 3)
    (lo : (-5 : BitVec 4).sle (estimateBits s c)) (hi : (estimateBits s c).sle 3) :
    let raw := repairUpperRows s c
    let fixed := repairHigh (digitBits (estimateBits s c)) raw.1 raw.2
    fixed.1 + fixed.2 = raw.1 + raw.2 ∧
      fixed.1.getLsbD 1 = fixed.1.getLsbD 0 ∧ fixed.2.getLsbD 1 = fixed.2.getLsbD 0 :=
  highFinite s.toFin c.toFin lo hi

private theorem estimateBits_signed (s c : BitVec 57) :
    (estimateBits (leading s) (leading c)).toInt = headSum s c := by
  unfold estimateBits leading headSum
  have ls := BitVec.le_toInt (s.extractLsb' 54 3)
  have hs := BitVec.toInt_lt (x := s.extractLsb' 54 3)
  have lc := BitVec.le_toInt (c.extractLsb' 54 3)
  have hc := BitVec.toInt_lt (x := c.extractLsb' 54 3)
  rw [BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by decide),
    BitVec.toInt_signExtend_of_le (by decide), Int.bmod_eq_of_le] <;> omega

private theorem rowHighCertificate (s c : BitVec 57)
    (lo : -(2^56 : Int) < s.toInt + c.toInt) (hi : s.toInt + c.toInt < 2^56) :
    let raw := repairUpperRows (leading s) (leading c)
    let fixed := repairHigh (rowDigit s c) raw.1 raw.2
    fixed.1 + fixed.2 = raw.1 + raw.2 ∧
      fixed.1.getLsbD 1 = fixed.1.getLsbD 0 ∧ fixed.2.getLsbD 1 = fixed.2.getLsbD 0 := by
  have bounds := headSum_bounds s c
  apply highCertificate
  · apply BitVec.sle_iff_toInt_le.mpr
    rw [estimateBits_signed]
    change -5 ≤ headSum s c
    omega
  · apply BitVec.sle_iff_toInt_le.mpr
    rw [estimateBits_signed]
    change headSum s c ≤ 3
    omega

private def setHigh (raw : BitVec 58) (head : BitVec 2) : BitVec 58 :=
  head ++ raw.setWidth 56

private def repair58 (digit : BitVec 2) (s c : BitVec 58) : BitVec 58 × BitVec 58 :=
  let high := repairHigh digit (s.extractLsb' 56 2) (c.extractLsb' 56 2)
  (setHigh s high.1, setHigh c high.2)

private theorem setHigh_parts (word : BitVec 58) :
    setHigh word (word.extractLsb' 56 2) = word := by
  have lo : word.extractLsb' 0 56 = word.setWidth 56 := by
    rw [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  have parts : (word.extractLsb' 56 2 ++ word.extractLsb' 0 56) = word :=
    BitVec.extractLsb'_append_extractLsb'
  rw [lo] at parts
  exact parts

private theorem setHigh_sum (s c : BitVec 58) (hs hc : BitVec 2)
    (eq : hs + hc = s.extractLsb' 56 2 + c.extractLsb' 56 2) :
    setHigh s hs + setHigh c hc = s+c := by
  have sum := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add] at sum
  have sn := congrArg BitVec.toNat (setHigh_parts s)
  have cn := congrArg BitVec.toNat (setHigh_parts c)
  simp only [setHigh, BitVec.toNat_append_eq_mul_add] at sn cn
  apply BitVec.eq_of_toNat_eq
  simp only [setHigh, BitVec.toNat_add, BitVec.toNat_append_eq_mul_add]
  rw [← sn, ← cn]
  omega

private theorem setHigh_sign (row : BitVec 58) (head : BitVec 2)
    (sign : head.getLsbD 1 = head.getLsbD 0) :
    ((setHigh row head).setWidth 57).signExtend 58 = setHigh row head := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i il
  by_cases low : i < 57
  · rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
    simp only [il, low, decide_true, ite_true, Bool.true_and]
  · have last : i = 57 := by omega
    subst i
    rw [BitVec.getLsbD_signExtend]
    change ((setHigh row head).setWidth 57).msb = (setHigh row head).getLsbD 57
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
    unfold setHigh
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append]
    exact sign.symm

/-- **Source:** Russinoff §§21.1–21.3, precision-specific low-bit corrections.
**Definition:** The number of low zero bits in a redundant row or divisor for this format.
**Rationale:** All lanes share the $2^{55}$ scaling convention while their input precision varies.
**Formalization:** Use the book's divisor correction at bit 0, 30, or 43. -/
def rowCutoff : ISA.Arm.Precision → Nat
  | .double => 0
  | .single => 30
  | .half => 43

private def clearLow (word : BitVec 58) (n : Nat) : BitVec 58 :=
  (word >>> n) <<< n

private def inputMultiple (p : ISA.Arm.Precision) (d : BitVec 58) (digit : BitVec 2) : BitVec 58 :=
  if digit == 1 then clearLow (~~~d) (rowCutoff p)
  else if digit == -1 then d else 0

private def raw58 (p : ISA.Arm.Precision) (s c : BitVec 57) (d : BitVec 58)
    (digit : BitVec 2) : BitVec 58 × BitVec 58 :=
  let rows := Add.compress3 ((s.signExtend 58) <<< 1) ((c.signExtend 58) <<< 1)
    (inputMultiple p d digit)
  let carry := rows.2 <<< 1
  (rows.1, if digit == 1 then carry ||| ((1 : BitVec 58) <<< rowCutoff p) else carry)

private theorem shiftedHead (row : BitVec 57) :
    (row.signExtend 58 <<< 1).extractLsb' 55 3 = leading row := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  unfold leading
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_signExtend]
  simp only [hi, decide_true, Bool.true_and, show 55+i < 58 by omega,
    show ¬55+i < 1 by omega, decide_false, Bool.not_false,
    show 55+i-1 = 54+i by omega, show 54+i < 57 by omega,
    show 54+i < 58 by omega, ite_true]

private theorem clearLowHead (word : BitVec 58) (cut : Nat) (small : cut ≤ 55) :
    (clearLow word cut).extractLsb' 55 3 = word.extractLsb' 55 3 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  unfold clearLow
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  simp only [hi, decide_true, Bool.true_and, show 55+i < 58 by omega,
    show ¬55+i < cut by omega, decide_false, Bool.not_false,
    show cut+(55+i-cut) = 55+i by omega]

private theorem divisorHigh (p : ISA.Arm.Precision) (d : BitVec 58) (digit : BitVec 2)
    (divisorHead : d.extractLsb' 55 3 = 1) :
    (inputMultiple p d digit).extractLsb' 55 3 = if digit == 1 then 6 else if digit == -1 then 1 else 0 := by
  have cut : rowCutoff p ≤ 55 := by cases p <;> decide
  unfold inputMultiple
  split
  · rw [clearLowHead _ _ cut]
    have eq : (~~~d).extractLsb' 55 3 = ~~~(d.extractLsb' 55 3) := by
      apply BitVec.eq_of_getLsbD_eq_iff.mpr
      intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_not, BitVec.getLsbD_not,
        BitVec.getLsbD_extractLsb']
      simp only [hi, decide_true, Bool.true_and, show 55+i < 58 by omega]
    rw [eq, divisorHead]
    rfl
  · split
    · exact divisorHead
    · rfl

private theorem carryHead (word : BitVec 58) :
    (word <<< 1).extractLsb' 56 2 = (word.extractLsb' 55 3).setWidth 2 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and, show 56+i < 58 by omega,
    show ¬56+i < 1 by omega, decide_false, Bool.not_false,
    show 56+i-1=55+i by omega, show i < 3 by omega]

private theorem zeroDigitHeads : ∀ a b : Fin 8,
    digitBits (estimateBits (BitVec.ofFin a) (BitVec.ofFin b)) = 0 →
      (BitVec.ofFin a &&& BitVec.ofFin b : BitVec 3) = 0 := by
  decide +kernel

/-- **Source:** Russinoff §21.3, the zero-digit branch of `nextRem58`.
**Statement:** When the selector returns zero, the unadjusted carry word already
has a zero most significant bit.
**Proof:** The three-bit heads add to minus one in this branch, so their bitwise AND is zero.
The two leading bits of the carry come from that AND.
**Formalization:** Zero-extending the shortened carry therefore agrees with the common compressor. -/
theorem zeroDigitCarryFits (s c : BitVec 57)
    (zero : selector.lower.eval (Env.push s (Env.push c Env.empty)) = 0) :
    let carry := ((s.signExtend 58 <<< 1) &&& (c.signExtend 58 <<< 1)) <<< 1
    (carry.setWidth 57).zeroExtend 58 = carry := by
  let carry := ((s.signExtend 58 <<< 1) &&& (c.signExtend 58 <<< 1)) <<< 1
  rw [← rowDigit_eq] at zero
  have noOverlap : leading s &&& leading c = 0 :=
    zeroDigitHeads (leading s).toFin (leading c).toFin zero
  have upper : carry.extractLsb' 56 2 = 0 := by
    change (((s.signExtend 58 <<< 1) &&& (c.signExtend 58 <<< 1)) <<< 1).extractLsb' 56 2 = _
    rw [carryHead, BitVec.extractLsb'_and, shiftedHead, shiftedHead, noOverlap]
    rfl
  have last := congrArg (fun w : BitVec 2 => w.getLsbD 1) upper
  rw [BitVec.getLsbD_extractLsb'] at last
  change (true && carry.getLsbD 57) = false at last
  simp only [Bool.true_and] at last
  change (carry.setWidth 57).zeroExtend 58 = carry
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases low : i < 57
  · simp only [hi, low, decide_true, Bool.true_and]
  · have edge : i=57 := by omega
    subst i
    exact last.symm

private theorem correctionHead (word : BitVec 58) (cut : Nat) (low : cut < 56) :
    (word ||| ((1 : BitVec 58) <<< cut)).extractLsb' 56 2 = word.extractLsb' 56 2 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  change (_ && (_ || (_ && !_ && (1#58).getLsbD (56+i-cut)))) = _
  rw [BitVec.getLsbD_one]
  simp only [hi, decide_true, Bool.true_and, show 56+i < 58 by omega,
    show ¬56+i < cut by omega, show ¬56+i-cut = 0 by omega, decide_false,
    Bool.not_false, Bool.and_false, Bool.or_false]

private theorem rawUpper (p : ISA.Arm.Precision) (s c : BitVec 57) (d : BitVec 58)
    (divisorHead : d.extractLsb' 55 3 = 1) :
    let rows := raw58 p s c d (rowDigit s c)
    let high := repairUpperRows (leading s) (leading c)
    rows.1.extractLsb' 56 2 = high.1 ∧ rows.2.extractLsb' 56 2 = high.2 := by
  let digit := rowDigit s c
  let a := s.signExtend 58 <<< 1
  let b := c.signExtend 58 <<< 1
  let m := inputMultiple p d digit
  let r := Add.compress3 a b m
  let h := repairUpperRows (leading s) (leading c)
  have hs : r.1.extractLsb' 55 3 =
      (Add.compress3 (leading s) (leading c)
        (if digit == 1 then 6 else if digit == -1 then 1 else 0)).1 := by
    change (a ^^^ b ^^^ m).extractLsb' 55 3 = _
    simp only [BitVec.extractLsb'_xor, a, b, shiftedHead, m, divisorHigh p d digit divisorHead]
    rfl
  have hc : r.2.extractLsb' 55 3 =
      (Add.compress3 (leading s) (leading c)
        (if digit == 1 then 6 else if digit == -1 then 1 else 0)).2 := by
    change ((a &&& b) ||| (a &&& m) ||| (b &&& m)).extractLsb' 55 3 = _
    simp only [BitVec.extractLsb'_or, BitVec.extractLsb'_and, a, b, shiftedHead,
      m, divisorHigh p d digit divisorHead]
    rfl
  change r.1.extractLsb' 56 2 = h.1 ∧
    (if digit == 1 then (r.2 <<< 1) ||| ((1 : BitVec 58) <<< rowCutoff p) else r.2 <<< 1).extractLsb' 56 2 = h.2
  constructor
  · have hh : r.1.extractLsb' 56 2 = (r.1.extractLsb' 55 3).extractLsb' 1 2 := by
      apply BitVec.eq_of_getLsbD_eq_iff.mpr
      intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
        show 1+i < 3 by omega, show 55+(1+i) = 56+i by omega]
    rw [hh, hs]
    rfl
  · have low : rowCutoff p < 56 := by cases p <;> decide
    split
    · rw [correctionHead _ _ low, carryHead, hc]
      rfl
    · rw [carryHead, hc]
      rfl

/-- **Source:** Russinoff §21.3, the auxiliary `nextRem58` of Lemmas 21.8–21.13.
**Definition:** Compress the doubled rows and divisor multiple, then repair the two sign bits.
**Rationale:** Sign-extension of the returned 57-bit rows must recover the auxiliary words.
**Formalization:** Complement and truncate the divisor and insert the correction carry at
the retained least significant bit when the selected digit is positive. -/
def nextRem58 (p : ISA.Arm.Precision) (s c : BitVec 57) (d : BitVec 58) :
    BitVec 58 × BitVec 58 :=
  let digit := rowDigit s c
  let rows := raw58 p s c d digit
  repair58 digit rows.1 rows.2

private theorem repair58_correct (p : ISA.Arm.Precision) (s c : BitVec 57) (d : BitVec 58)
    (divisorHead : d.extractLsb' 55 3 = 1)
    (lo : -(2^56 : Int) < s.toInt + c.toInt) (hi : s.toInt + c.toInt < 2^56) :
    let rows := raw58 p s c d (rowDigit s c)
    let fixed := nextRem58 p s c d
    fixed.1 + fixed.2 = rows.1 + rows.2 ∧
      (fixed.1.setWidth 57).signExtend 58 = fixed.1 ∧
      (fixed.2.setWidth 57).signExtend 58 = fixed.2 := by
  have upper := rawUpper p s c d divisorHead
  have facts := rowHighCertificate s c lo hi
  dsimp only [nextRem58, repair58]
  rw [upper.1, upper.2]
  refine ⟨setHigh_sum _ _ _ _ ?_, setHigh_sign _ _ facts.2.1, setHigh_sign _ _ facts.2.2⟩
  rw [upper.1, upper.2]
  exact facts.1

/-- **Source:** Russinoff §21.3, the low zero bits in Lemma 21.10.
**Definition:** A word has zero bits below the least significant active column of its format.
**Rationale:** The correction carry occupies that column without interfering with carry-save bits.
**Formalization:** A logical right shift followed by the opposite left shift fixes aligned words. -/
def RowAligned {width : Nat} (p : ISA.Arm.Precision) (word : BitVec width) : Prop :=
  (word >>> rowCutoff p) <<< rowCutoff p = word

private theorem aligned_bits {w : Nat} (cut : Nat) (u : BitVec w) :
    (u >>> cut) <<< cut = u ↔ ∀ i, i < cut → u.getLsbD i = false := by
  constructor
  · intro h i low
    rw [← h, BitVec.getLsbD_shiftLeft]
    simp [Nat.not_le.mpr low]
  · intro h
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i wi
    rw [BitVec.getLsbD_shiftLeft]
    by_cases low : i < cut
    · simp [Nat.not_le.mpr low, h i low]
    · rw [BitVec.getLsbD_ushiftRight]
      simp [Nat.le_of_not_gt low, wi]

private theorem clear_dvd {w : Nat} (cut : Nat) (u : BitVec w) :
    (u >>> cut) <<< cut = u ↔ 2^cut ∣ u.toNat := by
  let base := 2^cut
  have hp : 0 < base := Nat.two_pow_pos _
  have l : (u.toNat / base)*base < 2^w := Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) u.isLt
  have eq : (((u >>> cut) <<< cut).toNat) = (u.toNat / base)*base := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt l
  constructor
  · intro h
    refine ⟨u.toNat/base, ?_⟩
    rw [Nat.mul_comm, ← eq, h]
  · rintro ⟨n, hn⟩
    apply BitVec.eq_of_toNat_eq
    rw [eq, hn]
    dsimp [base] at hp
    rw [Nat.mul_comm (2^cut) n, Nat.mul_div_cancel _ hp]

private theorem aligned_dvd {w : Nat} (p : ISA.Arm.Precision) (u : BitVec w) :
    RowAligned p u ↔ 2^rowCutoff p ∣ u.toNat :=
  clear_dvd (rowCutoff p) u

private theorem shiftedBits {w : Nat} (cut : Nat) (u : BitVec w)
    (aligned : ∀ i, i < cut → u.getLsbD i = false) :
    ∀ i, i < cut+1 → (u <<< 1).getLsbD i = false := by
  intro i low
  rw [BitVec.getLsbD_shiftLeft]
  by_cases iz : i = 0
  · simp [iz]
  · rw [aligned _ (by omega)]
    simp

private theorem extendedBits (cut : Nat) (u : BitVec 57) (cutoff : cut ≤ 57)
    (aligned : ∀ i, i < cut → u.getLsbD i = false) :
    ∀ i, i < cut → (u.signExtend 58).getLsbD i = false := by
  intro i hi
  rw [BitVec.getLsbD_signExtend]
  simp only [show i < 58 by omega, show i < 57 by omega, decide_true, ite_true, Bool.true_and, aligned i hi]

private theorem multipleBits (p : ISA.Arm.Precision) (d : BitVec 58) (digit : BitVec 2)
    (aligned : RowAligned p d) :
    ∀ i, i < rowCutoff p → (inputMultiple p d digit).getLsbD i = false := by
  intro i hi
  unfold inputMultiple
  split
  · unfold clearLow
    rw [BitVec.getLsbD_shiftLeft]
    simp [hi]
  · split
    · exact (aligned_bits _ d).mp aligned i hi
    · simp

private theorem compressAligned (p : ISA.Arm.Precision) (s c : BitVec 57)
    (d : BitVec 58) (digit : BitVec 2)
    (sa : RowAligned p s) (ca : RowAligned p c) (da : RowAligned p d) :
    let rows := Add.compress3 (s.signExtend 58 <<< 1) (c.signExtend 58 <<< 1)
      (inputMultiple p d digit)
    (∀ i, i < rowCutoff p → rows.1.getLsbD i = false) ∧
      (∀ i, i < rowCutoff p → rows.2.getLsbD i = false) := by
  have cutoff : rowCutoff p ≤ 57 := by cases p <;> decide
  have sh := shiftedBits _ _ (extendedBits _ _ cutoff ((aligned_bits _ s).mp sa))
  have ch := shiftedBits _ _ (extendedBits _ _ cutoff ((aligned_bits _ c).mp ca))
  refine ⟨?_, ?_⟩ <;> intro i low <;> unfold Add.compress3
  · simp only [BitVec.getLsbD_xor, sh i (by omega), ch i (by omega),
      multipleBits p d digit da i low, Bool.false_xor]
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, sh i (by omega), ch i (by omega),
      Bool.false_and, Bool.or_self]

private theorem inputCorrection (p : ISA.Arm.Precision) (d : BitVec 58) (digit : BitVec 2)
    (aligned : RowAligned p d) (valid : digit = 0 ∨ digit = 1 ∨ digit = -1) :
    let carry : BitVec 58 := if digit == 1 then 1 <<< rowCutoff p else 0
    inputMultiple p d digit + carry = -(digit.signExtend 58 * d) := by
  rcases valid with rfl | rfl | rfl
  · change (0#58 + 0#58) = -(0#58*d)
    rw [BitVec.zero_mul, BitVec.neg_zero, BitVec.zero_add]
  · change clearLow (~~~d) (rowCutoff p) + (1#58 <<< rowCutoff p) = -(1#58*d)
    rw [BitVec.one_mul, BitVec.neg_eq_not_add]
    have ⟨k, hk⟩ := (aligned_dvd p d).mp aligned
    have lt := d.isLt
    apply BitVec.eq_of_toNat_eq
    simp only [clearLow, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      BitVec.toNat_not, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    change ((((2^58 - 1 - d.toNat) / 2^rowCutoff p) * 2^rowCutoff p) % 2^58 +
        (1 * 2^rowCutoff p) % 2^58) % 2^58 = ((2^58 - 1 - d.toNat)+1) % 2^58
    cases p <;> simp only [rowCutoff] at hk ⊢ <;> omega
  · change d+0#58 = -((-1#58)*d)
    rw [BitVec.neg_mul, BitVec.neg_neg, BitVec.one_mul, BitVec.add_zero]

private theorem carryCorrection (p : ISA.Arm.Precision) (s c : BitVec 57) (d : BitVec 58)
    (sa : RowAligned p s) (ca : RowAligned p c) (da : RowAligned p d) :
    let rows := Add.compress3 (s.signExtend 58 <<< 1) (c.signExtend 58 <<< 1)
      (inputMultiple p d 1)
    (rows.2 <<< 1) ||| ((1 : BitVec 58) <<< rowCutoff p) =
      (rows.2 <<< 1) + ((1 : BitVec 58) <<< rowCutoff p) := by
  let rows := Add.compress3 (s.signExtend 58 <<< 1) (c.signExtend 58 <<< 1) (inputMultiple p d 1)
  let cut := rowCutoff p
  let carry := rows.2 <<< 1
  let unit := (1 : BitVec 58) <<< cut
  have abits : ∀ i, i < cut+1 → carry.getLsbD i = false :=
    shiftedBits _ _ (compressAligned p s c d 1 sa ca da).2
  have divis := (clear_dvd (cut+1) carry).mp ((aligned_bits (cut+1) carry).mpr abits)
  obtain ⟨k, hk⟩ := divis
  have unitValue : unit.toNat = 2^cut := by
    have cutRange : cut < 58 := by dsimp [cut]; cases p <;> decide
    rw [show unit = (1 : BitVec 58) <<< cut by rfl, BitVec.toNat_shiftLeft]
    change (1 <<< cut) % 2^58 = 2^cut
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) cutRange)]
  have combine := Nat.two_pow_add_eq_or_of_lt (b := 2^cut)
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self cut)) k
  have safe := (carry ||| unit).isLt
  rw [BitVec.toNat_or, hk, unitValue, ← combine] at safe
  apply BitVec.eq_of_toNat_eq
  change (carry ||| unit).toNat = (carry+unit).toNat
  rw [BitVec.toNat_or, BitVec.toNat_add, hk, unitValue, ← combine, Nat.mod_eq_of_lt safe]

private theorem digitBits_valid (estimate : BitVec 4) :
    digitBits estimate = 0 ∨ digitBits estimate = 1 ∨ digitBits estimate = -1 := by
  unfold digitBits
  split
  · split <;> decide
  · decide

private theorem raw58_mod (p : ISA.Arm.Precision) (s c : BitVec 57) (d : BitVec 58)
    (sa : RowAligned p s) (ca : RowAligned p c) (da : RowAligned p d) :
    let digit := rowDigit s c
    let rows := raw58 p s c d digit
    rows.1 + rows.2 = 2*(s.signExtend 58+c.signExtend 58) - digit.signExtend 58*d := by
  let digit := rowDigit s c
  let carry : BitVec 58 := if digit == 1 then 1 <<< rowCutoff p else 0
  let m := inputMultiple p d digit
  let rows := Add.compress3 (s.signExtend 58 <<< 1) (c.signExtend 58 <<< 1) m
  have val : rows.1 + (rows.2 <<< 1) = 2*(s.signExtend 58+c.signExtend 58) + m := by
    have shift (x : BitVec 58) : x <<< 1 = 2*x := by
      rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
      rfl
    simpa only [rows, shift, updateRows] using updateRows_correct (s.signExtend 58) (c.signExtend 58) m
  have hc : m+carry = -(digit.signExtend 58*d) :=
    inputCorrection p d digit da (digitBits_valid _)
  have rawCarry : (raw58 p s c d digit).2 = (rows.2 <<< 1) + carry := by
    by_cases h : digit = 1
    · simp only [raw58, rows, m, carry, h, beq_self_eq_true, ite_true]
      exact carryCorrection p s c d sa ca da
    · simp only [raw58, rows, m, carry, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true,
        ite_false]
      exact (BitVec.add_zero _).symm
  change rows.1 + (raw58 p s c d digit).2 = _
  rw [rawCarry, ← BitVec.add_assoc, val, BitVec.add_assoc, hc, BitVec.sub_eq_add_neg]

private theorem nextAligned (p : ISA.Arm.Precision) (s c : BitVec 57) (d : BitVec 58)
    (sa : RowAligned p s) (ca : RowAligned p c) (da : RowAligned p d) :
    let rows := nextRem58 p s c d
    RowAligned p (rows.1.setWidth 57) ∧ RowAligned p (rows.2.setWidth 57) := by
  let digit := rowDigit s c
  let raw := raw58 p s c d digit
  have bits := compressAligned p s c d digit sa ca da
  have cutoff : rowCutoff p < 56 := by cases p <;> decide
  have lo : ∀ i, i < rowCutoff p → raw.1.getLsbD i = false := bits.1
  have hi : ∀ i, i < rowCutoff p → raw.2.getLsbD i = false := by
    intro i below
    have carry := shiftedBits _ _ bits.2 i (by omega)
    change (if digit == 1 then _ else _ : BitVec 58).getLsbD i = _
    split
    · rw [BitVec.getLsbD_or, carry, BitVec.getLsbD_shiftLeft]
      simp [below]
    · exact carry
  have trim (u : BitVec 58) (head : BitVec 2)
      (uBits : ∀ i, i < rowCutoff p → u.getLsbD i = false) :
      RowAligned p ((setHigh u head).setWidth 57) := by
    apply (aligned_bits _ _).mpr
    intro i low
    unfold setHigh
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
    simp [show i < 56 by omega, uBits i low]
  change RowAligned p ((repair58 digit raw.1 raw.2).1.setWidth 57) ∧
    RowAligned p ((repair58 digit raw.1 raw.2).2.setWidth 57)
  exact ⟨trim _ _ lo, trim _ _ hi⟩

/-- **Source:** Russinoff §21.3, Lemmas 21.8–21.14.
**Definition:** The 57-bit next-state remainder rows stored by the radix-2 digit stage.
**Rationale:** The auxiliary sign bits are used in the correctness proof and are redundant in storage.
**Formalization:** Take the low 57 bits of each repaired 58-bit row. -/
def nextRemainder (p : ISA.Arm.Precision) (s c : BitVec 57) (d : BitVec 58) :
    BitVec 57 × BitVec 57 :=
  let rows := nextRem58 p s c d
  (rows.1.setWidth 57, rows.2.setWidth 57)

private theorem normalized_head (d : BitVec 58)
    (lo : 2^55 ≤ d.toInt) (hi : d.toInt < 2^56) :
    d.extractLsb' 55 3 = 1 := by
  have unsigned : (d.toNat : Int) = d.toInt := by
    have h := BitVec.toNat_toInt_of_sle (x := d) (BitVec.sle_iff_toInt_le.mpr (by
      change 0 ≤ d.toInt
      omega))
    rw [← h, Int.toNat_of_nonneg (by omega)]
  have low : 2^55 ≤ d.toNat := by omega
  have high : d.toNat < 2^56 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  change (d.toNat / 2^55) % 8 = 1
  omega

/-- **Source:** Russinoff §21.3, Lemmas 21.9–21.14.
**Statement:** The next rows preserve the exact signed remainder recurrence and its half-open bound.
**Proof:** The repair preserves the 58-bit modular sum and makes each high bit a
copy of the sign bit below it. The residual bound makes the 58-bit congruence
unique in the range of the two signed 57-bit rows.
**Formalization:** State the recurrence in integer units of $2^{-55}$, together with the alignment invariant. -/
theorem nextRemainder_correct (p : ISA.Arm.Precision) (s c : BitVec 57) (d : BitVec 58)
    (sa : RowAligned p s) (ca : RowAligned p c) (da : RowAligned p d)
    (dl : 2^55 ≤ d.toInt) (dh : d.toInt < 2^56)
    (lo : -d.toInt ≤ s.toInt+c.toInt) (hi : s.toInt+c.toInt < d.toInt) :
    let rows := nextRemainder p s c d
    let digit := (selector.lower.eval (Env.push s (Env.push c Env.empty))).toInt
    let next := 2*(s.toInt+c.toInt) - digit*d.toInt
    rows.1.toInt + rows.2.toInt = next ∧
      -d.toInt ≤ next ∧ next < d.toInt ∧ RowAligned p rows.1 ∧ RowAligned p rows.2 := by
  let fixed := nextRem58 p s c d
  let rows := nextRemainder p s c d
  let digit := rowDigit s c
  let next := 2*(s.toInt+c.toInt) - digit.toInt*d.toInt
  have repair := repair58_correct p s c d (normalized_head d dl dh) (by omega) (by omega)
  have raw := raw58_mod p s c d sa ca da
  have modWord : fixed.1 + fixed.2 = BitVec.ofInt 58 next := by
    rw [repair.1, raw]
    unfold next
    have ext {w : Nat} (x : BitVec w) (hw : w ≤ 58) :
        BitVec.ofInt 58 x.toInt = x.signExtend 58 := by
      calc
        _ = BitVec.ofInt 58 (x.signExtend 58).toInt := by rw [BitVec.toInt_signExtend_of_le hw]
        _ = _ := BitVec.ofInt_toInt
    simp only [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_neg,
      ← BitVec.sub_eq_add_neg, BitVec.ofInt_toInt]
    rw [ext s (by decide), ext c (by decide), ext digit (by decide)]
    rfl
  have decodedLeft : fixed.1.toInt = rows.1.toInt := by
    rw [← repair.2.1, BitVec.toInt_signExtend_of_le (by decide)]
    rfl
  have decodedRight : fixed.2.toInt = rows.2.toInt := by
    rw [← repair.2.2, BitVec.toInt_signExtend_of_le (by decide)]
    rfl
  have modSigned := congrArg BitVec.toInt modWord
  simp only [BitVec.toInt_add, BitVec.toInt_ofInt, decodedLeft, decodedRight] at modSigned
  have bound : -d.toInt ≤ next ∧ next < d.toInt := by
    unfold next digit
    rw [rowDigit_eq]
    exact selector_residual_bound s c d.toInt dl lo hi
  have lowLeft := BitVec.le_toInt rows.1
  have lowRight := BitVec.le_toInt rows.2
  have highLeft := BitVec.toInt_lt (x := rows.1)
  have highRight := BitVec.toInt_lt (x := rows.2)
  have eq : rows.1.toInt + rows.2.toInt = next := by
    simp only [Int.bmod_def] at modSigned
    split at modSigned <;> split at modSigned <;> omega
  rw [← rowDigit_eq]
  exact ⟨eq, bound.1, bound.2, nextAligned p s c d sa ca da⟩

/-!
## Quotient registers and the clock schedule

A digit advances two quotient prefixes. One register holds the current
prefix and one holds its predecessor. A digit of $-1$ selects the borrowed
prefix before appending its final bit. The predecessor register uses the
borrowed prefix for a digit of zero as well. Here the prefix is stored in
integer units of the current digit place, so both updates are one-bit
appends at the least significant end.

The word state starts immediately after the prescribed initial digit $1$.
We initialize the two signed rows directly as $X$ and $-D$ for normalized
fixed-point operands $X,D$. These values start with the exact signed sum
$X-D$ and leave the selector free to choose the ensuing signed digits.
After setup, each iterative clock applies three dependent digit updates.
-/

/-- **Source:** Russinoff §§21.1–21.3, the two remainder and two quotient registers.
**Definition:** The word state for the iterative phase of one divider lane.
**Rationale:** The redundant remainder and quotient predecessor avoid a carry-propagating
operation between digit decisions.
**Formalization:** The 55-bit prefix stores an integer coefficient at the current digit place. -/
structure WordState where
  sum : BitVec 57
  carry : BitVec 57
  quotient : BitVec 55
  predecessor : BitVec 55

/-- **Source:** Russinoff §21.2, Lemmas 21.3 and 21.4.
**Definition:** Initialize the iterative state after the prescribed first digit.
**Rationale:** The remainder is $X-D$, with an initial prefix of one and predecessor zero.
**Formalization:** Store $X$ and $-D$ directly as the two signed remainder words. -/
def wordSetup (x d : BitVec 58) : WordState :=
  ⟨x.setWidth 57, (-d).setWidth 57, 1, 0⟩

private def wordAppend (q qm : BitVec 55) (digit : BitVec 2) : BitVec 55 × BitVec 55 :=
  let retained := if digit.slt 0 then qm else q
  let prev := if digit.sle 0 then qm else q
  ((retained <<< 1) ||| (digit.setWidth 1).zeroExtend 55,
   (prev <<< 1) ||| ((digit - 1).setWidth 1).zeroExtend 55)

private theorem shiftOrOne (w : BitVec 55) :
    (w <<< 1) ||| (1 : BitVec 55) = (w <<< 1)+1 := by
  let n := (w <<< 1).toNat
  have even : 2*(n/2) = n := by
    dsimp [n]
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have bit : n + 1 = n ||| 1 := by
    conv => lhs; rw [← even]
    conv => rhs; rw [← even]
    exact Nat.two_pow_add_eq_or_of_lt (by decide : 1 < 2^1) _
  have bound := ((w <<< 1) ||| (1 : BitVec 55)).isLt
  change (n ||| 1) < 2^55 at bound
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_add]
  change n ||| 1 = (n+1) % 2^55
  rw [bit, Nat.mod_eq_of_lt bound]

private theorem doubleShift (w : BitVec 55) : w <<< 1 = 2*w := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
  rfl

private theorem wordAppend_correct (q : Int) (digit : BitVec 2)
    (legal : digit = 0 ∨ digit = 1 ∨ digit = -1) :
    wordAppend (BitVec.ofInt 55 q) (BitVec.ofInt 55 (q-1)) digit =
      (BitVec.ofInt 55 (2*q + digit.toInt), BitVec.ofInt 55 (2*q + digit.toInt-1)) := by
  have sub (value : Int) : BitVec.ofInt 55 (value-1) = BitVec.ofInt 55 value - 1 := by
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
    rfl
  rw [sub, sub]
  simp only [BitVec.ofInt_add, BitVec.ofInt_mul]
  generalize BitVec.ofInt 55 q = w
  have predecessor (w : BitVec 55) : 2*(w-1)+1=2*w-1 := by
    rw [BitVec.mul_sub]
    change 2*w-((1 : BitVec 55)+1)+1 = 2*w-1
    rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
  rcases legal with rfl | rfl | rfl
  · change ((w <<< 1) ||| 0#55, ((w-1) <<< 1) ||| 1) = (2*w+0, 2*w+0-1)
    rw [shiftOrOne, BitVec.or_zero, doubleShift, doubleShift, predecessor]
    change (2*w, 2*w-1) = (2*w+0#55, 2*w+0#55-1)
    rw [BitVec.add_zero]
  · change ((w <<< 1) ||| 1, (w <<< 1) ||| 0#55) = (2*w+1, 2*w+1-1)
    rw [shiftOrOne, BitVec.or_zero, doubleShift, BitVec.add_sub_cancel]
  · change (((w-1) <<< 1) ||| 1, ((w-1) <<< 1) ||| 0#55) = (2*w+(-1), 2*w+(-1)-1)
    rw [shiftOrOne, BitVec.or_zero, doubleShift, predecessor, BitVec.mul_sub,
      ← BitVec.sub_eq_add_neg, BitVec.sub_sub]
    rfl

/-- **Source:** Russinoff §21.3, one radix-2 digit.
**Definition:** Select a digit, update the exact signed rows, and append to both quotient prefixes.
**Rationale:** Both paths use the same digit selected from the old remainder heads.
**Formalization:** Wire the same lowered selector to the remainder and quotient transitions. -/
def wordStep (p : ISA.Arm.Precision) (d : BitVec 58) (old : WordState) : WordState :=
  let rows := nextRemainder p old.sum old.carry d
  let digit := rowDigit old.sum old.carry
  let prefixes := wordAppend old.quotient old.predecessor digit
  ⟨rows.1, rows.2, prefixes.1, prefixes.2⟩

/-- **Source:** Russinoff §21.1, the three-digit iterative phase.
**Definition:** Observe the finite-word state after setup and a given number of clocks.
**Rationale:** Each clock groups three digit steps, while setup supplies the first digit separately.
**Formalization:** Reuse the generic digit schedule and the same word update at each index. -/
def wordObserved (p : ISA.Arm.Precision) (x d : BitVec 58) (clocks : Nat) : WordState :=
  Model.DigitSchedule.clockRun (fun _ => wordStep p d) (fun _ => 3) (wordSetup x d) clocks

/-- **Source:** Russinoff §21.1, format-specific iteration counts.
**Definition:** Return the number of iterative clocks after setup.
**Rationale:** The selected format determines how many quotient bits must be produced.
**Formalization:** Half, single, and double precision use 4, 9, and 18 clocks. -/
def iterativeClocks : ISA.Arm.Precision → Nat
  | .half => 4
  | .single => 9
  | .double => 18

/-- **Source:** Russinoff §§21.1–21.3, Eq. (10.4) and Lemmas 21.5 and 21.14.
**Definition:** A reachable word state represents an exact scaled dividend and bounded remainder.
**Rationale:** The current prefix fixes the amount of the dividend already accounted for.
**Formalization:** Track its coefficient modulo 55 bits and the exact signed sum of both
aligned remainder rows. -/
def WordInvariant (p : ISA.Arm.Precision) (x d : Int) (digits : Nat)
    (state : WordState) : Prop :=
  let r := state.sum.toInt + state.carry.toInt
  RowAligned p state.sum ∧ RowAligned p state.carry ∧ -d ≤ r ∧ r < d ∧
    ∃ q : Int, state.quotient = BitVec.ofInt 55 q ∧
      state.predecessor = BitVec.ofInt 55 (q-1) ∧ d*q+r = x*2^digits

private theorem shorten_signed (word : BitVec 58)
    (lo : -(2^56 : Int) ≤ word.toInt) (hi : word.toInt < 2^56) :
    (word.setWidth 57).toInt = word.toInt := by
  rw [BitVec.toInt_setWidth, ← Int.bmod_bmod_of_dvd (m := 2^58) (by decide), ← BitVec.toInt_eq_toNat_bmod]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem setup_align (p : ISA.Arm.Precision) (x d : BitVec 58)
    (xa : RowAligned p x) (da : RowAligned p d) :
    RowAligned p (wordSetup x d).sum ∧ RowAligned p (wordSetup x d).carry := by
  have w57 : rowCutoff p ≤ 57 := by cases p <;> decide
  have dvd57 : (2 : Nat)^rowCutoff p ∣ 2^57 := Nat.pow_dvd_pow _ w57
  have dvd58 : (2 : Nat)^rowCutoff p ∣ 2^58 := Nat.pow_dvd_pow _ (by omega)
  change RowAligned p (x.setWidth 57) ∧ RowAligned p ((-d).setWidth 57)
  rw [aligned_dvd, aligned_dvd, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.dvd_mod_iff dvd57, Nat.dvd_mod_iff dvd57]
  refine ⟨(aligned_dvd p x).mp xa, ?_⟩
  by_cases dz : d = 0
  · simp [dz]
  · have zeroLess : (0 : BitVec 58) < d := by
      rw [BitVec.lt_def]
      have nz : d.toNat ≠ 0 := fun h => dz (BitVec.eq_of_toNat_eq h)
      change 0 < d.toNat
      omega
    rw [BitVec.toNat_neg_of_pos zeroLess]
    exact Nat.dvd_sub dvd58 ((aligned_dvd p d).mp da)

private theorem wordSetup_correct (p : ISA.Arm.Precision) (x d : BitVec 58)
    (xa : RowAligned p x) (da : RowAligned p d)
    (xl : 2^55 ≤ x.toInt) (xh : x.toInt < 2^56)
    (dl : 2^55 ≤ d.toInt) (dh : d.toInt < 2^56) :
    WordInvariant p x.toInt d.toInt 0 (wordSetup x d) := by
  have neg : (-d).toInt = -d.toInt := by
    rw [BitVec.toInt_neg, Int.bmod_eq_of_le] <;> omega
  have s := shorten_signed x (by omega) xh
  have c := shorten_signed (-d) (by omega) (by omega)
  have a := setup_align p x d xa da
  unfold WordInvariant
  change RowAligned p (wordSetup x d).sum ∧ RowAligned p (wordSetup x d).carry ∧
      -d.toInt ≤ (x.setWidth 57).toInt + ((-d).setWidth 57).toInt ∧
      (x.setWidth 57).toInt + ((-d).setWidth 57).toInt < d.toInt ∧ _
  simp only [wordSetup] at *
  rw [s, c, neg]
  exact ⟨a.1, a.2, by omega, by omega, 1, rfl, rfl, by simp; omega⟩

private theorem wordStep_invariant (p : ISA.Arm.Precision) (x : Int) (d : BitVec 58)
    (da : RowAligned p d) (dl : 2^55 ≤ d.toInt) (dh : d.toInt < 2^56)
    (j : Nat) (state : WordState) (inv : WordInvariant p x d.toInt j state) :
    WordInvariant p x d.toInt (j+1) (wordStep p d state) := by
  obtain ⟨sa, ca, lo, hi, q, hq, hm, hval⟩ := inv
  let k := rowDigit state.sum state.carry
  have rem := nextRemainder_correct p state.sum state.carry d sa ca da dl dh lo hi
  rw [← rowDigit_eq] at rem
  have app := wordAppend_correct q k (digitBits_valid _)
  have q₁ : (wordStep p d state).quotient = BitVec.ofInt 55 (2*q+k.toInt) := by
    simp only [wordStep, hq, hm]
    exact congrArg Prod.fst app
  have q₂ : (wordStep p d state).predecessor = BitVec.ofInt 55 (2*q+k.toInt-1) := by
    simp only [wordStep, hq, hm]
    exact congrArg Prod.snd app
  change _ ∧ _ ∧ _ ∧ _ ∧ ∃ a, _ = BitVec.ofInt 55 a ∧ _ = BitVec.ofInt 55 (a-1) ∧ _
  refine ⟨rem.2.2.2.1, rem.2.2.2.2, ?_, ?_, 2*q+k.toInt, q₁, q₂, ?_⟩
  · exact rem.1 ▸ rem.2.1
  · exact rem.1 ▸ rem.2.2.1
  · change d.toInt*(2*q+k.toInt) + ((nextRemainder p state.sum state.carry d).1.toInt +
      (nextRemainder p state.sum state.carry d).2.toInt) = x*2^(j+1)
    rw [rem.1, Int.pow_succ]
    grind

/-!
### Reading one three-digit clock

Take a half-precision lane with normalized significands $x=1$ and
$d=3/2$. In this example every row is a multiple of $2^{54}$, so
the table gives exact row values in units of $2^{54}$.

| Completed digits after setup | Sum row | Carry row | Quotient coefficient | Next digit |
| --- | ---: | ---: | ---: | ---: |
| 0 | 2 | -3 | 1 | 0 |
| 1 | 2 | -4 | 2 | -1 |
| 2 | 3 | -4 | 3 | 0 |
| 3 | 2 | -4 | 6 | -1 |

The $0,-1,0$ decisions fit inside one iterative clock. The resulting
coefficient 6 at place $1/8$ represents $Q=3/4$. The row sum is $-2$
in the table's units and thus represents $R=-1$ at scale $2^{55}$.
Combining the two contributions gives $dQ+(1/8)R=1$, the original
normalized dividend.
-/

/-- **Source:** Russinoff §§21.2–21.3, worked finite-word clock.
**Statement:** The half-precision word datapath stores coefficient six and remainder
minus one after the first grouped clock for normalized dividend one and divisor three halves.
**Proof:** Evaluate setup and three finite-word digit stages.
**Formalization:** Units of $2^{-55}$ connect the signed row sum to the mathematical remainder. -/
theorem wordCycle_example :
    let x := BitVec.ofNat 58 (2^55)
    let d := BitVec.ofNat 58 (3*2^54)
    let state := wordObserved .half x d 1
    state.quotient = 6 ∧ state.sum.toInt+state.carry.toInt = -(2^55 : Int) := by
  decide +kernel

private theorem wordDigits (clock : Nat) :
    Model.DigitSchedule.digitsBefore (fun _ => 3) clock = 3*clock := by
  induction clock with
  | zero => rfl
  | succ clock ih =>
    simp only [Model.DigitSchedule.digitsBefore, ih]
    omega

/-- **Source:** Russinoff §21.3, exact signed remainder and on-the-fly quotient invariants.
**Statement:** After setup and any number of iterative clocks the word circuit has
the exact recurrence invariant at digit position $3c$.
**Proof:** Combine signed initialization, the single-digit word contract, and the
grouped-clock induction theorem.
**Formalization:** Require normalized fixed-point operands and the low-column alignment for the chosen format. -/
theorem wordObserved_correct (p : ISA.Arm.Precision) (x d : BitVec 58)
    (xa : RowAligned p x) (da : RowAligned p d)
    (xl : 2^55 ≤ x.toInt) (xh : x.toInt < 2^56)
    (dl : 2^55 ≤ d.toInt) (dh : d.toInt < 2^56) (clock : Nat) :
    WordInvariant p x.toInt d.toInt (3*clock) (wordObserved p x d clock) := by
  rw [← wordDigits clock]
  exact Model.DigitSchedule.clockRun_invariant (fun _ => wordStep p d) (fun _ => 3)
    (wordSetup x d) (WordInvariant p x.toInt d.toInt)
    (wordSetup_correct p x d xa da xl xh dl dh) (wordStep_invariant p x.toInt d da dl dh) clock

/-!
## Correcting the finite-word quotient

After the final clock, adding the two remainder words gives the signed
remainder because its magnitude is within the signed 57-bit interval.
The sign selects the quotient or the predecessor. The chosen prefix is
always a nonnegative integer below $2^{55}$ for the configured clocks.
This justifies reading it as an unsigned 55-bit word even when the
uncorrected register represents an integer at the wrap boundary.
-/

/-- **Source:** Russinoff §21.4, Lemmas 21.15–21.17.
**Definition:** Correct the finite-word quotient using the final remainder.
**Rationale:** The negative interval selects the predecessor, and both the zero remainder and
the negated divisor indicate exactness on the digit grid.
**Formalization:** Carry-propagate the final remainder once, and read the selected prefix as unsigned. -/
def wordTruncated (p : ISA.Arm.Precision) (x d : BitVec 58) (clock : Nat) : Int × Bool :=
  let state := wordObserved p x d clock
  let r := (state.sum+state.carry).toInt
  let q := if r < 0 then state.predecessor else state.quotient
  ((q.toNat : Int), decide (r = 0 ∨ r = -d.toInt))

/-- **Source:** Russinoff §21.4, Lemmas 21.15–21.17.
**Statement:** The finite-word circuit returns the floor and exactness of the normalized
quotient on its final digit grid.
**Proof:** Decode the quotient and signed residual, apply the half-open floor adjustment,
then use the normalized operand bounds to justify the unsigned register read.
**Formalization:** Up to 18 iterative clocks fit all corrected prefixes in the 55-bit register. -/
theorem wordTruncated_correct (p : ISA.Arm.Precision) (x d : BitVec 58)
    (xa : RowAligned p x) (da : RowAligned p d)
    (xl : 2^55 ≤ x.toInt) (xh : x.toInt < 2^56)
    (dl : 2^55 ≤ d.toInt) (dh : d.toInt < 2^56)
    (clock : Nat) (fits : 3*clock ≤ 54) :
    let z := (2 : Rat)^(3*clock) * ((x.toInt : Rat)/(d.toInt : Rat))
    wordTruncated p x d clock = (z.floor, decide (z=(z.floor : Rat))) := by
  let state := wordObserved p x d clock
  let r := state.sum.toInt+state.carry.toInt
  let X := (x.toInt : Rat)
  let D := (d.toInt : Rat)
  let scale := (2 : Rat)^(3*clock)
  let z := scale*(X/D)
  obtain ⟨_, _, lo, hi, q, hq, hm, value⟩ :=
    wordObserved_correct p x d xa da xl xh dl dh clock
  change -d.toInt ≤ r at lo
  change r < d.toInt at hi
  have rem : (state.sum+state.carry).toInt = r := by
    rw [BitVec.toInt_add]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have dp : 0 < D := Rat.intCast_pos.mpr (by omega)
  have sp : 0 < scale := Rat.pow_pos (by decide)
  have xp : 0 < X := Rat.intCast_pos.mpr (by omega)
  have xu : X < 2*D := by
    have h := Rat.intCast_lt_intCast.mpr (show x.toInt < 2*d.toInt by omega)
    simpa only [Rat.intCast_mul, Rat.intCast_ofNat] using h
  have zlo : 0 ≤ z :=
    Rat.le_of_lt (Rat.mul_pos sp ((Rat.lt_div_iff dp).mpr (by simpa using xp)))
  have zhi : z < ((2^55 : Int) : Rat) := by
    have hp : (2 : Nat)^(3*clock) ≤ 2^54 := Nat.pow_le_pow_right (by decide) fits
    have hscale := Rat.natCast_le_natCast.mpr hp
    simp only [Rat.natCast_pow] at hscale
    change scale ≤ (2 : Rat)^54 at hscale
    have left := Rat.mul_lt_mul_of_pos_left ((Rat.div_lt_iff dp).mpr xu) sp
    have right := Rat.mul_le_mul_of_nonneg_right hscale (by decide : (0 : Rat) ≤ 2)
    have cap : (2 : Rat)^54 * 2 = ((2^55 : Int) : Rat) := by decide +kernel
    rw [cap] at right
    change scale * (X/D) < ((2^55 : Int) : Rat)
    grind
  have loRat : -D ≤ (r : Rat) := Rat.intCast_le_intCast.mpr lo
  have hiRat : (r : Rat) < D := Rat.intCast_lt_intCast.mpr hi
  have lower : -1 ≤ (r : Rat)/D := by
    apply Rat.not_lt.mp
    intro bad
    have := (Rat.div_lt_iff dp).mp bad
    grind
  have upper : (r : Rat)/D < 1 := (Rat.div_lt_iff dp).mpr (by grind)
  have equation := Rat.intCast_inj.mpr value
  change ((d.toInt*q+r : Int) : Rat) = ((x.toInt*2^(3*clock) : Int) : Rat) at equation
  rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat] at equation
  have val : z = (q : Rat) + (r : Rat)/D := by
    have cx := Rat.div_mul_cancel (a := X) (b := D) (by grind)
    have cr := Rat.div_mul_cancel (a := (r : Rat)) (b := D) (by grind)
    change D*(q : Rat)+(r : Rat) = X*scale at equation
    dsimp [z]
    grind
  have sign : (r : Rat)/D < 0 ↔ r < 0 := by
    rw [Rat.div_lt_iff dp, Rat.zero_mul, Rat.intCast_neg_iff]
  have exactness : (r : Rat)/D = 0 ∨ (r : Rat)/D = -1 ↔ r = 0 ∨ r = -d.toInt := by
    have cancel := Rat.div_mul_cancel (a := (r : Rat)) (b := D) (by grind)
    have hzero : (r : Rat) = 0 ↔ r = 0 := Rat.intCast_eq_zero_iff
    have hneg : (r : Rat) = -D ↔ r = -d.toInt := by exact Rat.intCast_inj
    constructor <;> intro h <;> rcases h with h | h <;> grind
  have ⟨floor, exactFloor⟩ := floorAdjust_spec q ((r : Rat)/D) lower upper
  rw [← val] at floor exactFloor
  simp only [sign] at floor
  have exactGrid := exactFloor.trans exactness
  have qlo : 0 ≤ z.floor := Rat.le_floor_iff.mpr zlo
  have qhi : z.floor < 2^55 := Rat.floor_lt_iff.mpr zhi
  have selectWord : (if r < 0 then state.predecessor else state.quotient) =
      BitVec.ofInt 55 z.floor := by
    change state.quotient = _ at hq
    change state.predecessor = _ at hm
    rw [floor]
    by_cases sign : r < 0 <;> simp only [sign, hq, hm, ite_true, ite_false]
  have readWord : ((BitVec.ofInt 55 z.floor).toNat : Int) = z.floor := by
    rw [BitVec.toNat_ofInt]
    change ((z.floor % (2^55 : Int)).toNat : Int) = z.floor
    rw [Int.emod_eq_of_lt qlo qhi, Int.toNat_of_nonneg qlo]
  change (((if (state.sum+state.carry).toInt < 0 then state.predecessor else state.quotient).toNat : Int),
    decide ((state.sum+state.carry).toInt = 0 ∨ (state.sum+state.carry).toInt = -d.toInt)) =
      (z.floor, decide (z=(z.floor : Rat)))
  rw [rem, selectWord, readWord]
  simp only [exactGrid]

/-!
## Dividing by a power of two

When the normalized divisor is one, its word is exactly $2^{55}$.
The exact normalized quotient then equals the dividend's 55-fraction-bit
significand. The bypass sends this exact prefix to the same coarsening
and guard/sticky logic as the feedback path. The result continues to
round on the output grid selected from the true quotient exponent.
-/

/-- **Source:** Russinoff §21.2, the power-of-two bypass.
**Definition:** Supply the final quotient prefix directly when the normalized divisor is one.
**Rationale:** Dividing by a power of two changes the exponent while preserving the normalized
dividend significand.
**Formalization:** Coarsen the exactly represented dividend to the same grid as the digit recurrence. -/
def wordFine (p : ISA.Arm.Precision) (x d : BitVec 58) (clock : Nat) : Int × Bool :=
  if d = BitVec.ofNat 58 (2^55) then
    Radix8.coarsen (x.toInt, true) (55-3*clock)
  else wordTruncated p x d clock

/-- **Source:** Russinoff §§21.2 and 21.4, final quotient grid.
**Statement:** The power-of-two bypass and the word recurrence return the same exact truncation
and exactness contract.
**Proof:** The bypass discards known low positions from the exact normalized dividend, while the
general path uses the signed remainder correction.
**Formalization:** The observed clock index determines the shared quotient grid. -/
theorem wordFine_correct (p : ISA.Arm.Precision) (x d : BitVec 58)
    (xa : RowAligned p x) (da : RowAligned p d)
    (xl : 2^55 ≤ x.toInt) (xh : x.toInt < 2^56)
    (dl : 2^55 ≤ d.toInt) (dh : d.toInt < 2^56)
    (clock : Nat) (fits : 3*clock ≤ 54) :
    let z := (2 : Rat)^(3*clock) * ((x.toInt : Rat)/(d.toInt : Rat))
    wordFine p x d clock = (z.floor, decide (z=(z.floor : Rat))) := by
  unfold wordFine
  split
  · rename_i bypass
    have dv : (d.toInt : Rat) = 2^55 := by rw [bypass]; decide +kernel
    let drop := 55-3*clock
    have powSplit : (2 : Rat)^55 = 2^(3*clock)*2^drop := by
      have e : 3*clock+drop = 55 := by dsimp [drop]; omega
      have h := Rat.intCast_inj.mpr (Int.pow_add 2 (3*clock) drop)
      simpa only [e, Rat.intCast_pow, Rat.intCast_mul, Rat.intCast_ofNat] using h
    have dropPos : 0 < (2 : Rat)^drop := Rat.pow_pos (by decide)
    have cap : 0 < (2 : Rat)^55 := Rat.pow_pos (by decide)
    let X := (x.toInt : Rat)
    have c1 := Rat.div_mul_cancel (a := X) (b := 2^drop) (by grind)
    have c2 := Rat.div_mul_cancel (a := X) (b := (2 : Rat)^55) (by grind)
    have units : X/2^drop = 2^(3*clock)*(X/2^55) := by grind
    have h := Radix8.coarsen_spec X drop
    change Radix8.coarsen (x.toInt, true) drop = _
    rw [dv, ← units]
    simp only [X, Rat.floor_intCast, decide_true] at h
    exact h
  · exact wordTruncated_correct p x d xa da xl xh dl dh clock fits

/-- **Source:** Russinoff §§21.1 and 21.4, configured clocks and final quotient shifts.
**Definition:** Retain the guard-grid quotient and its exactness at the requested place.
**Rationale:** A clock may compute surplus digit positions, which contribute to the sticky bit.
**Formalization:** Use the format's configured clock count and the shared coarsening datapath. -/
def wordQuotientBits (p : ISA.Arm.Precision) (x d : BitVec 58) (places : Nat) : Int × Bool :=
  let clocks := iterativeClocks p
  Radix8.coarsen (wordFine p x d clocks) (3*clocks-places)

/-- **Source:** Russinoff §21.4, Lemmas 21.17 and 21.18.
**Statement:** At any retained grid supported by the format, the finite-word result
contains the true floor and exactness.
**Proof:** Apply the finite-word truncation contract and coarsen both pieces together.
**Formalization:** One theorem covers the precisions and the additional guard place. -/
theorem wordQuotientBits_correct (p : ISA.Arm.Precision) (x d : BitVec 58)
    (xa : RowAligned p x) (da : RowAligned p d)
    (xl : 2^55 ≤ x.toInt) (xh : x.toInt < 2^56)
    (dl : 2^55 ≤ d.toInt) (dh : d.toInt < 2^56)
    (places : Nat) (enough : places ≤ 3*iterativeClocks p) :
    let z := (2 : Rat)^places*((x.toInt : Rat)/(d.toInt : Rat))
    wordQuotientBits p x d places = (z.floor, decide (z=(z.floor : Rat))) := by
  let clocks := iterativeClocks p
  let magnitude := (x.toInt : Rat)/(d.toInt : Rat)
  have fit : 3*clocks ≤ 54 := by dsimp [clocks]; cases p <;> decide
  have powSplit : (2 : Rat)^(3*clocks) = 2^places * 2^(3*clocks-places) := by
    have h : (2 : Int)^(3*clocks) = 2^places * 2^(3*clocks-places) := by
      rw [← Int.pow_add, show places+(3*clocks-places)=3*clocks by dsimp [clocks]; omega]
    simpa only [Rat.intCast_pow, Rat.intCast_mul, Rat.intCast_ofNat] using Rat.intCast_inj.mpr h
  have enoughPos : 0 < (2 : Rat)^(3*clocks-places) := Rat.pow_pos (by decide)
  have units : 2^(3*clocks)*magnitude/2^(3*clocks-places) = 2^places*magnitude := by
    have h := Rat.div_mul_cancel (a := 2^(3*clocks)*magnitude) (b := 2^(3*clocks-places)) (by grind)
    grind
  change Radix8.coarsen (wordFine p x d clocks) (3*clocks-places) = _
  rw [wordFine_correct p x d xa da xl xh dl dh clocks fit, Radix8.coarsen_spec]
  change ((2^(3*clocks)*magnitude/2^(3*clocks-places)).floor, _) = _
  rw [units]

open FormalArithmetic.Float

/-- **Source:** Russinoff §21.4, the quotient rounding path.
**Definition:** Round the finite-word divider result on an explicit normalized binary grid.
**Rationale:** The retained quotient prefix supplies the guard bit and its exactness supplies sticky.
**Formalization:** A positive exponent scale, if needed by a lane, is applied after this stage. -/
def wordRoundGrid (p : ISA.Arm.Precision) (mode : RoundingMode) (negative : Bool)
    (x d : BitVec 58) (places : Nat) : Rounded :=
  Radix8.roundGuarded mode negative (2/2^places) (wordQuotientBits p x d places)

/-- **Source:** Russinoff §21.4, rounded normalized result.
**Statement:** With enough guard-grid places, the finite-word quotient rounds exactly
as the signed mathematical quotient, including inexactness.
**Proof:** Compare the word truncation to the half-grid floor and apply guard/sticky rounding.
**Formalization:** The result covers all rounding modes and all three configurations. -/
theorem wordRoundGrid_correct (p : ISA.Arm.Precision) (mode : RoundingMode) (negative : Bool)
    (x d : BitVec 58) (xa : RowAligned p x) (da : RowAligned p d)
    (xl : 2^55 ≤ x.toInt) (xh : x.toInt < 2^56)
    (dl : 2^55 ≤ d.toInt) (dh : d.toInt < 2^56)
    (places : Nat) (enough : places ≤ 3*iterativeClocks p) :
    let magnitude := (x.toInt : Rat)/(d.toInt : Rat)
    wordRoundGrid p mode negative x d places =
      roundGrid mode (2/2^places) (if negative then -magnitude else magnitude) := by
  let m := (x.toInt : Rat)/(d.toInt : Rat)
  have dp : 0 < (d.toInt : Rat) := Rat.intCast_pos.mpr (by omega)
  have xp : 0 < (x.toInt : Rat) := Rat.intCast_pos.mpr (by omega)
  have mp : 0 < m := (Rat.lt_div_iff dp).mpr (by simpa)
  have pp : (0 : Rat) < 2^places := Rat.pow_pos (by decide)
  have sp : (0 : Rat) < 2/2^places := (Rat.lt_div_iff pp).mpr (by grind)
  have cancel := Rat.div_mul_cancel (a := (2 : Rat)) (b := 2^places) (by grind)
  have cancel' := Rat.div_mul_cancel (a := m) (b := (2/2^places : Rat)) (by grind)
  have eqn : 2*(m/(2/2^places)) = 2^places*m := by grind
  have h := Radix8.roundGuarded_correct mode negative (2/2^places) m sp mp
  unfold wordRoundGrid
  rw [wordQuotientBits_correct p x d xa da xl xh dl dh places enough]
  simpa only [eqn] using h

private theorem natScale (n : Nat) : binaryScale (n : Int) = (2 : Rat)^n := by
  simp [binaryScale, Rat.zpow_natCast]

/-- **Source:** Russinoff §21.4, quotient shifts for normal and subnormal outputs.
**Definition:** Round a scaled quotient onto the requested output grid.
**Rationale:** For a tiny result, each exponent below the smallest normal contributes another
discarded position to sticky.
**Formalization:** The normalized dividend and divisor are finite words, the exponents are signed,
and the rounding interface has one explicit grid. -/
def wordRoundAt (p : ISA.Arm.Precision) (mode : RoundingMode) (negative : Bool)
    (x d : BitVec 58) (exponent grid : Int) : Rounded :=
  let clock := iterativeClocks p
  let drop := (grid-(exponent+1-(3*clock : Nat))).toNat
  Radix8.roundGuarded mode negative (binaryScale grid)
    (Radix8.coarsen (wordFine p x d clock) drop)

/-- **Source:** Russinoff §21.4, quotient shifts and exactness conditions.
**Statement:** The scaled finite-word datapath rounds correctly on every grid that can be reached
by discarding digits, including arbitrarily coarse grids needed for underflow.
**Proof:** Relate the integer drop count to an equality of positive binary scales, then apply
the floor/guard/sticky correctness theorems.
**Formalization:** The grid is selected by the output policy and no floating rounding occurs before it. -/
theorem wordRoundAt_correct (p : ISA.Arm.Precision) (mode : RoundingMode) (negative : Bool)
    (x d : BitVec 58) (xa : RowAligned p x) (da : RowAligned p d)
    (xl : 2^55 ≤ x.toInt) (xh : x.toInt < 2^56)
    (dl : 2^55 ≤ d.toInt) (dh : d.toInt < 2^56)
    (exponent grid : Int) (coarse : exponent+1-(3*iterativeClocks p : Nat) ≤ grid) :
    let mag := ((x.toInt : Rat)/(d.toInt : Rat))*binaryScale exponent
    wordRoundAt p mode negative x d exponent grid =
      roundGrid mode (binaryScale grid) (if negative then -mag else mag) := by
  let c := iterativeClocks p
  let drop := (grid-(exponent+1-(3*c : Nat))).toNat
  let quotient := (x.toInt : Rat)/(d.toInt : Rat)
  let mag := quotient*binaryScale exponent
  have fit : 3*c ≤ 54 := by dsimp [c]; cases p <;> decide
  have drops : (drop : Int)+exponent+1 = grid+((3*c : Nat) : Int) := by dsimp [drop, c]; omega
  have sc : (2 : Rat)^drop*binaryScale exponent*2 = binaryScale grid*2^(3*c) := by
    rw [← natScale, ← natScale, ← binaryScale_add, show (2 : Rat)=binaryScale 1 by decide +kernel,
      ← binaryScale_add, drops, binaryScale_add]
  have gp := binaryScale_pos grid
  have ep := binaryScale_pos exponent
  have positive := Rat.pow_pos (n:=drop) (by decide : (0 : Rat)<2)
  have cc := Rat.div_mul_cancel (a := 2^(3*c)*quotient) (b := 2^drop) (by grind)
  have gc := Rat.div_mul_cancel (a := mag) (b := binaryScale grid) (by grind)
  have dp : 0 < (d.toInt : Rat) := Rat.intCast_pos.mpr (by omega)
  have xp : 0 < (x.toInt : Rat) := Rat.intCast_pos.mpr (by omega)
  have mp : 0<mag := Rat.mul_pos ((Rat.lt_div_iff dp).mpr (by simpa using xp)) ep
  have gridEq : (2^(3*c)*quotient)/2^drop = 2*(mag/binaryScale grid) := by dsimp [mag] at *; grind
  change Radix8.roundGuarded mode negative (binaryScale grid)
    (Radix8.coarsen (wordFine p x d c) drop) = _
  rw [wordFine_correct p x d xa da xl xh dl dh c fit, Radix8.coarsen_spec]
  change Radix8.roundGuarded _ _ _ (((2^(3*c)*quotient)/2^drop).floor,_) = _
  rw [gridEq]
  exact Radix8.roundGuarded_correct mode negative _ mag gp mp

end FormalArithmetic.Datapath.Radix2
