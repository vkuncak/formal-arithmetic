import FormalArithmetic.Datapath.IntegerDivision

/-!
# The six-stage detector for powers of two

A power-of-two divisor turns the magnitude calculation into a shift.
Detecting that shortcut on a signed input takes care. For example, +8 has
one set bit and −8 has a run of leading ones in two’s complement. Russinoff
§19.2 and the accompanying `idiv8.pc` use one occupancy word `v`
and six flag words. The stage with half-width `h` pairs positions `j` and
`j+h`. Every old flag merges by OR, the new flag is the XOR of the two
occupancy bits, and the occupancy word merges by OR. The live widths are
32, 16, 8, 4, 2, and 1. The output ANDs bit zero of all six flag words.

For a single occupied group, each previous flag follows its occupied half
and the new XOR flag is set. If both halves are occupied, the new flag
clears and records that the group has more than one set bit. A group with
no set bits has clear occupancy and clear flags. The proof tracks exact
population counts for the live positions and uses these three cases at
every stage.

For a negative input, the source first forms `(x << 1) ^ x`. Adjacent
bits then encode the positions where the bit pattern changes. A
two's-complement negative power of two has zero bits below its set-bit
index and one bits at and above it. The shift and XOR turn that single
transition into a one-hot word. Conversely the transitions reconstruct
the bit pattern starting from zero below the word.

See the original [ACL2 pseudocode](https://github.com/acl2/acl2/blob/1552bf78633132de2f27267bed4f5848ec13c8ea/books/projects/arm/second/idiv8/idiv8.pc#L64-L88).
-/

set_option autoImplicit false

namespace FormalArithmetic.Datapath.IntegerDivision

private structure PowerState (w : Nat) where
  occupancy : BitVec w
  flags : List (BitVec w)

private def mergeFlag {w : Nat} (h : Nat) (r : BitVec w) : BitVec w := r ||| (r >>> h)

private def foldStage {w : Nat} (s : PowerState w) (h : Nat) : PowerState w :=
  let high := s.occupancy >>> h
  ⟨s.occupancy ||| high, s.flags.map (mergeFlag h) ++ [s.occupancy ^^^ high]⟩

private def foldStages {w : Nat} : Nat → PowerState w → PowerState w
  | 0, s => s
  | n+1, s => foldStages n (foldStage s (2^n))

private def allAt {w : Nat} (flags : List (BitVec w)) (j : Nat) : Bool :=
  flags.all (fun r => r.getLsbD j)

private def acceptsAt {w : Nat} (s : PowerState w) (j : Nat) : Bool :=
  s.occupancy.getLsbD j && allAt s.flags j

private def mergeCounts (count : Nat → Nat) (h j : Nat) : Nat := count j + count (h+j)

private structure PowerInvariant {w : Nat} (s : PowerState w) (active : Nat)
    (count : Nat → Nat) : Prop where
  occupied : ∀ j < active, s.occupancy.getLsbD j = decide (0 < count j)
  empty : ∀ j < active, count j = 0 → ∀ r ∈ s.flags, r.getLsbD j = false
  one : ∀ j < active, acceptsAt s j = decide (count j = 1)

private theorem flagBit {w : Nat} (r : BitVec w) (h j : Nat) :
    (mergeFlag h r).getLsbD j = (r.getLsbD j || r.getLsbD (h+j)) := by
  simp [mergeFlag, BitVec.getLsbD_or]

private theorem flagsWithEmpty {w : Nat} (flags : List (BitVec w)) (h j : Nat)
    (right : Bool) (empty : ∀ r ∈ flags, r.getLsbD (if right then h+j else j) = false) :
    allAt (flags.map (mergeFlag h)) j = allAt flags (if right then j else h+j) := by
  induction flags with
  | nil => rfl
  | cons r flags ih =>
    have er := empty r (by simp)
    have et : ∀ t ∈ flags, t.getLsbD (if right then h+j else j) = false :=
      fun t ht => empty t (by simp [ht])
    have tail := ih et
    change ((mergeFlag h r).getLsbD j && allAt (flags.map (mergeFlag h)) j) =
      (r.getLsbD (if right then j else h+j) && allAt flags (if right then j else h+j))
    rw [flagBit, tail]
    cases right <;> simp_all

private theorem initialInvariant {w : Nat} (bits : BitVec w) :
    PowerInvariant ⟨bits, []⟩ w (fun j => (bits.getLsbD j).toNat) := by
  constructor
  · intro j _
    cases bits.getLsbD j <;> decide
  · simp
  · intro j _
    change (bits.getLsbD j && true) = _
    cases bits.getLsbD j <;> decide

private theorem foldInvariant {w : Nat} {s : PowerState w} {count : Nat → Nat} (h : Nat)
    (inv : PowerInvariant s (2*h) count) :
    PowerInvariant (foldStage s h) h (mergeCounts count h) := by
  have occ (j : Nat) : (foldStage s h).occupancy.getLsbD j =
      (s.occupancy.getLsbD j || s.occupancy.getLsbD (h+j)) := by
    simp [foldStage, BitVec.getLsbD_or]
  have newFlag (j : Nat) : (s.occupancy ^^^ (s.occupancy >>> h)).getLsbD j =
      (s.occupancy.getLsbD j ^^ s.occupancy.getLsbD (h+j)) := by simp
  constructor
  · intro j hj
    rw [occ, inv.occupied j (by omega), inv.occupied (h+j) (by omega), mergeCounts]
    by_cases l : 0 < count j
    · have s : 0 < count j + count (h+j) := by omega
      simp [l, s]
    · by_cases r : 0 < count (h+j)
      · have s : 0 < count j + count (h+j) := by omega
        simp [l, r, s]
      · have s : ¬ 0 < count j + count (h+j) := by omega
        simp [l, r, s]
  · intro j hj zero r hr
    have l : count j = 0 := by unfold mergeCounts at zero; omega
    have u : count (h+j) = 0 := by unfold mergeCounts at zero; omega
    have el := inv.empty j (by omega) l
    have eh := inv.empty (h+j) (by omega) u
    change r ∈ s.flags.map (mergeFlag h) ++ [s.occupancy ^^^ (s.occupancy >>> h)] at hr
    rw [List.mem_append, List.mem_map, List.mem_singleton] at hr
    rcases hr with ⟨t, ht, rfl⟩ | rfl
    · rw [flagBit, el t ht, eh t ht]; rfl
    · rw [newFlag, inv.occupied j (by omega), inv.occupied (h+j) (by omega), l, u]; rfl
  · intro j hj
    change ((foldStage s h).occupancy.getLsbD j &&
      allAt (s.flags.map (mergeFlag h) ++ [s.occupancy ^^^ (s.occupancy >>> h)]) j) = _
    rw [occ]
    simp only [allAt, List.all_append, List.all_cons, List.all_nil, Bool.and_true, newFlag]
    change ((s.occupancy.getLsbD j || s.occupancy.getLsbD (h+j)) &&
      (allAt (s.flags.map (mergeFlag h)) j && (s.occupancy.getLsbD j ^^ s.occupancy.getLsbD (h+j)))) = _
    have lo := inv.occupied j (by omega)
    have hi := inv.occupied (h+j) (by omega)
    have il := inv.one j (by omega)
    have iu := inv.one (h+j) (by omega)
    change (s.occupancy.getLsbD j && allAt s.flags j) = _ at il
    change (s.occupancy.getLsbD (h+j) && allAt s.flags (h+j)) = _ at iu
    by_cases l : count j = 0
    · have er := flagsWithEmpty s.flags h j false (inv.empty j (by omega) l)
      rw [er, lo, l]
      change ((false || s.occupancy.getLsbD (h+j)) &&
        (allAt s.flags (h+j) && (false ^^ s.occupancy.getLsbD (h+j)))) = _
      rw [mergeCounts, l, Nat.zero_add, ← iu]
      cases (s.occupancy.getLsbD (h+j)) <;> simp
    · by_cases u : count (h+j) = 0
      · have er := flagsWithEmpty s.flags h j true (inv.empty (h+j) (by omega) u)
        rw [er, hi, u]
        change ((s.occupancy.getLsbD j || false) &&
          (allAt s.flags j && (s.occupancy.getLsbD j ^^ false))) = _
        rw [mergeCounts, u, Nat.add_zero, ← il]
        cases (s.occupancy.getLsbD j) <;> simp
      · have lp : 0 < count j := by omega
        have hp : 0 < count (h+j) := by omega
        rw [lo, hi, decide_eq_true lp, decide_eq_true hp]
        simp [mergeCounts, show count j + count (h+j) ≠ 1 by omega]

private def sumCounts (count : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumCounts count n + count n

private theorem sumCounts_split (c : Nat → Nat) (a b : Nat) :
    sumCounts c (a+b) = sumCounts c a + sumCounts (fun j => c (a+j)) b := by
  induction b with
  | zero => simp [sumCounts]
  | succ b ih => simp [sumCounts, ih, Nat.add_assoc]

private theorem sumCounts_merge (c : Nat → Nat) (h : Nat) :
    sumCounts (mergeCounts c h) h = sumCounts c (2*h) := by
  have distributed (n : Nat) : sumCounts (mergeCounts c h) n =
      sumCounts c n + sumCounts (fun j => c (h+j)) n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumCounts, mergeCounts, ih]; omega
  rw [distributed, show 2*h = h+h by omega, sumCounts_split]

private theorem foldStages_count {w : Nat} (n : Nat) (s : PowerState w) (c : Nat → Nat)
    (inv : PowerInvariant s (2^n) c) :
    PowerInvariant (foldStages n s) 1 (fun _ => sumCounts c (2^n)) := by
  induction n generalizing s c with
  | zero =>
    change PowerInvariant s 1 c at inv
    constructor
    · intro j hj; obtain rfl : j = 0 := by omega
      simpa [foldStages, sumCounts] using inv.occupied 0 (by decide)
    · intro j hj; obtain rfl : j = 0 := by omega
      simpa [foldStages, sumCounts] using inv.empty 0 (by decide)
    · intro j hj; obtain rfl : j = 0 := by omega
      simpa [foldStages, sumCounts] using inv.one 0 (by decide)
  | succ n ih =>
    have exp : 2^(n+1) = 2 * 2^n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [exp] at inv ⊢
    have next := foldInvariant (2^n) inv
    have h := ih (foldStage s (2^n)) (mergeCounts c (2^n)) next
    rw [sumCounts_merge] at h
    exact h

private theorem foldStages_flagLength {w : Nat} (n : Nat) (s : PowerState w) :
    (foldStages n s).flags.length = s.flags.length + n := by
  induction n generalizing s with
  | zero => simp [foldStages]
  | succ n ih => simp only [foldStages, ih, foldStage, List.length_append, List.length_map, List.length_cons,
      List.length_nil]; omega

private def unsignedDetector (word : BitVec 64) : Bool :=
  allAt (foldStages 6 ⟨word, []⟩).flags 0

private theorem unsignedDetector_count (word : BitVec 64) :
    unsignedDetector word = decide (sumCounts (fun j => (word.getLsbD j).toNat) 64 = 1) := by
  let s := foldStages 6 (⟨word, []⟩ : PowerState 64)
  have inv := foldStages_count 6 ⟨word, []⟩ (fun j => (word.getLsbD j).toNat) (initialInvariant word)
  have h := inv.one 0 (by decide)
  change (s.occupancy.getLsbD 0 && allAt s.flags 0) = _ at h
  change allAt s.flags 0 = _
  rw [← h]
  cases occ : s.occupancy.getLsbD 0
  · have occupied := inv.occupied 0 (by decide)
    change s.occupancy.getLsbD 0 = _ at occupied
    rw [occ] at occupied
    have zero : sumCounts (fun j => (word.getLsbD j).toNat) 64 = 0 := by
      have neg := decide_eq_false_iff_not.mp occupied.symm
      change ¬ 0 < sumCounts (fun j => (word.getLsbD j).toNat) 64 at neg
      omega
    have empty := inv.empty 0 (by decide) zero
    have len := foldStages_flagLength 6 (⟨word, []⟩ : PowerState 64)
    change s.flags.length = 6 at len
    cases rows : s.flags with
    | nil => simp [rows] at len
    | cons r rs =>
      have rz := empty r (by change r ∈ s.flags; rw [rows]; simp)
      change (r.getLsbD 0 && allAt rs 0) = (false && (r.getLsbD 0 && allAt rs 0))
      rw [rz]
      rfl
  · rfl

private theorem sumZero (bits : Nat → Bool) (n : Nat) :
    sumCounts (fun j => (bits j).toNat) n = 0 ↔ ∀ j < n, bits j = false := by
  induction n with
  | zero => simp [sumCounts]
  | succ n ih =>
    rw [sumCounts]
    constructor
    · intro h j hj
      have old : sumCounts (fun j => (bits j).toNat) n = 0 := by omega
      by_cases e : j = n
      · subst j
        cases v : bits n
        · rfl
        · rw [v, Bool.toNat_true] at h; omega
      · exact ih.mp old j (by omega)
    · intro h
      rw [ih.mpr (fun j hj => h j (by omega)), h n (by omega)]
      rfl

private def Single (bits : Nat → Bool) (n : Nat) : Prop :=
  ∃ k < n, bits k = true ∧ ∀ j < n, j ≠ k → bits j = false

private theorem sumOne (bits : Nat → Bool) (n : Nat) :
    sumCounts (fun j => (bits j).toNat) n = 1 ↔ Single bits n := by
  induction n with
  | zero => simp [sumCounts, Single]
  | succ n ih =>
    rw [sumCounts]
    cases bit : bits n
    · rw [Bool.toNat_false, Nat.add_zero, ih]
      constructor
      · rintro ⟨k, hk, one, only⟩
        refine ⟨k, by omega, one, ?_⟩
        intro j hj ne
        by_cases e : j = n
        · simpa [e] using bit
        · exact only j (by omega) ne
      · rintro ⟨k, hk, one, only⟩
        have hn : k ≠ n := by intro e; subst k; rw [bit] at one; contradiction
        exact ⟨k, by omega, one, fun j hj ne => only j (by omega) ne⟩
    · rw [Bool.toNat_true]
      constructor
      · intro h
        have zero : sumCounts (fun j => (bits j).toNat) n = 0 := by omega
        exact ⟨n, by omega, bit, fun j hj ne => (sumZero bits n).mp zero j (by omega)⟩
      · rintro ⟨k, hk, one, only⟩
        have e : k = n := by
          apply Decidable.byContradiction
          intro h
          have q := only n (by omega) (Ne.symm h)
          rw [bit] at q
          contradiction
        subst k
        rw [(sumZero bits n).mpr (fun j hj => only j (by omega) (by omega))]

private theorem single_word {w : Nat} (word : BitVec w) :
    Single (fun j => word.getLsbD j) w ↔ ∃ k < w, word = BitVec.twoPow w k := by
  constructor
  · rintro ⟨k, hk, one, only⟩
    refine ⟨k, hk, BitVec.eq_of_getLsbD_eq_iff.mpr ?_⟩
    intro j hj
    rw [BitVec.getLsbD_twoPow]
    by_cases e : j = k
    · subst j; simp [one, hk]
    · simp [only j hj e, hk, Ne.symm e]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, hk, ?_, ?_⟩
    · simp [hk]
    · intro j _ ne
      simp [BitVec.getLsbD_twoPow, Ne.symm ne]

private theorem unsignedDetector_iff (word : BitVec 64) :
    unsignedDetector word = true ↔ ∃ k < 64, word = BitVec.twoPow 64 k := by
  rw [unsignedDetector_count, decide_eq_true_eq, sumOne]
  exact single_word word

private def transitions {w : Nat} (x : BitVec w) : BitVec w := (x <<< 1) ^^^ x

private theorem transitions_injective {w : Nat} {x y : BitVec w}
    (eq : transitions x = transitions y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro j
  induction j with
  | zero =>
    intro hj
    have bit := congrArg (fun word : BitVec w => word.getLsbD 0) eq
    simpa [transitions] using bit
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    have bit := congrArg (fun word : BitVec w => word.getLsbD (j+1)) eq
    simp only [transitions, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft] at bit
    simp only [hj, decide_true, Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le j)),
      decide_false, Bool.not_false, Bool.and_true, Bool.true_and, Nat.add_sub_cancel] at bit
    rw [h] at bit
    exact Bool.xor_right_inj.mp bit

private theorem negativePowerBits {w k j : Nat} (hk : k < w) (hj : j < w) :
    (-(BitVec.twoPow w k)).getLsbD j = decide (k ≤ j) := by
  have pos : 0#w < BitVec.twoPow w k := by
    rw [BitVec.lt_def, BitVec.toNat_zero, BitVec.toNat_twoPow_of_lt hk]
    exact Nat.two_pow_pos _
  have factor : 2^w - 2^k = (2^k : Nat) * (2^(w-k)-1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add, show k+(w-k)=w by omega]
  rw [← BitVec.testBit_toNat, BitVec.toNat_neg_of_pos pos, BitVec.toNat_twoPow_of_lt hk, factor,
    Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases le : k ≤ j
  · simp [le, show j-k < w-k by omega]
  · simp [le]

private theorem transitions_negativePower {w k : Nat} (hk : k < w) :
    transitions (-(BitVec.twoPow w k)) = BitVec.twoPow w k := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro j hj
  rw [transitions, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, negativePowerBits hk hj,
    BitVec.getLsbD_twoPow]
  cases j with
  | zero => simp [hk]
  | succ j =>
    rw [show j+1-1=j by omega, negativePowerBits hk (by omega : j < w)]
    by_cases le : k ≤ j
    · have s : k ≤ j+1 := by omega
      have ne : k ≠ j+1 := by omega
      simp [hj, hk, le, s, ne]
    · by_cases eq : k = j+1
      · simp [hj, eq]
      · have n : ¬ k ≤ j+1 := by omega
        simp [hj, hk, le, eq, n]

private theorem transitions_iff {w : Nat} (x : BitVec w) :
    (∃ k < w, transitions x = BitVec.twoPow w k) ↔ ∃ k < w, -x = BitVec.twoPow w k := by
  constructor
  · rintro ⟨k, hk, h⟩
    have xeq := transitions_injective (h.trans (transitions_negativePower hk).symm)
    exact ⟨k, hk, by rw [xeq, BitVec.neg_neg]⟩
  · rintro ⟨k, hk, h⟩
    have xeq : x = -(BitVec.twoPow w k) := by rw [← h, BitVec.neg_neg]
    exact ⟨k, hk, by rw [xeq, transitions_negativePower hk]⟩

private theorem wordPower_iff {w : Nat} (x : BitVec w) :
    (∃ k < w, x = BitVec.twoPow w k) ↔ x.toNat = 2^x.toNat.log2 := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [BitVec.toNat_twoPow_of_lt hk, Nat.log2_two_pow]
  · intro h
    have hs : 2^x.toNat.log2 < 2^w := by rw [← h]; exact x.isLt
    have hw : x.toNat.log2 < w := by
      apply Decidable.byContradiction
      intro n
      have := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : w ≤ x.toNat.log2)
      omega
    exact ⟨x.toNat.log2, hw, BitVec.eq_of_toNat_eq (h.trans (BitVec.toNat_twoPow_of_lt hw).symm)⟩

/-- **Source:** Russinoff §19.2, `isPow2` in the accompanying `idiv8.pc`.
**Definition:** Test a 64-bit divisor for a one-hot magnitude with the six source reduction stages.
**Rationale:** The shifted XOR handles negative words before the parallel occupancy reduction.
**Formalization:** The six shift distances are powers of two descending from 32 to one. -/
def isPower64 (x : BitVec 64) (negative : Bool) : Bool :=
  unsignedDetector (if negative then transitions x else x)

/-- **Source:** Russinoff §19.2, Lemmas 19.9–19.13.
**Statement:** The six-stage detector accepts exactly a nonzero power-of-two magnitude, including the most negative signed word.
**Proof:** Preserve the per-position population invariant under each OR and XOR stage, then invert the negative-input transition code.
**Formalization:** Negation takes place at width 64, and the leading-power comparison uses the unsigned decoded magnitude. -/
theorem isPower64_iff (x : BitVec 64) (negative : Bool) :
    let w := if negative then -x else x
    isPower64 x negative = true ↔ w.toNat = 2^w.toNat.log2 := by
  cases negative
  · exact (unsignedDetector_iff x).trans (wordPower_iff x)
  · exact (unsignedDetector_iff (transitions x)).trans ((transitions_iff x).trans (wordPower_iff (-x)))

private theorem wordMagnitude {w : Nat} (word : BitVec w) (signed : Bool) :
    (if signed && word.msb then -word else word).toNat =
      (if signed then word.toInt else (word.toNat : Int)).natAbs := by
  cases signed
  · simp
  · cases s : word.msb
    · simp [BitVec.toInt_eq_toNat_of_msb s]
    · have must := BitVec.msb_eq_true_iff_two_mul_ge.mp s
      have nz : 0 < word.toNat := by have := Nat.two_pow_pos w; omega
      have p : 0#w < word := by rw [BitVec.lt_def, BitVec.toNat_zero]; exact nz
      have ws : word.toInt = (word.toNat : Int) - (2^w : Nat) := by
        simp [BitVec.toInt_eq_msb_cond, s]
      have natAbsEq : word.toInt.natAbs = 2^w - word.toNat := by
        rw [← Int.natAbs_neg word.toInt, ws, Int.neg_sub,
          ← Int.ofNat_sub (Nat.le_of_lt word.isLt), Int.natAbs_natCast]
      simp [BitVec.toNat_neg_of_pos p, natAbsEq]

private theorem powerScale (n k : Nat) :
    2^k*n = 2^(2^k*n).log2 ↔ n = 2^n.log2 := by
  by_cases hn : n = 0
  · simp [hn]
  have log (i : Nat) : (2^i*n).log2 = i + n.log2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show 2^(i+1)*n = 2*(2^i*n) by rw [Nat.pow_succ]; ac_rfl,
        Nat.log2_two_mul (by exact Nat.mul_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos _)) hn), ih]
      omega
  rw [log, Nat.pow_add]
  exact Nat.mul_left_cancel_iff (Nat.two_pow_pos k)

/-- **Source:** Russinoff §19.1, `mskB` and `sgnB` before the power-of-two early exit.
**Definition:** Take the sign from the original divisor port and clear the low half for a 32-bit operation.
**Rationale:** The upper half has uniform placement in the source detector.
**Formalization:** Reuse all six levels for either input width. -/
def detectorPort (y : BitVec 64) (int32 signed : Bool) : Bool :=
  let masked := if int32 then y.extractLsb' 32 32 ++ 0#32 else y
  isPower64 masked (signed && y.msb)

/-- **Source:** Russinoff §§19.1–19.2, Lemmas 19.3–19.4 and 19.13.
**Statement:** The source port mask and sign controls detect exactly when the decoded integer operand has power-of-two magnitude.
**Proof:** The mask in 32-bit mode multiplies the selected operand by $2^{32}$ without changing its sign or whether its magnitude is a power of two.
**Formalization:** Connect the exact detector to the same signed/unsigned operand decoder used by division. -/
theorem detectorPort_correct (y : BitVec 64) (int32 signed : Bool) :
    let b := operand y int32 signed
    detectorPort y int32 signed = true ↔ b.natAbs = 2^b.natAbs.log2 := by
  have h := isPower64_iff (if int32 then y.extractLsb' 32 32 ++ 0#32 else y) (signed && y.msb)
  dsimp only at h
  dsimp only [detectorPort]
  rw [h]
  cases int32
  · simp only [Bool.false_eq_true, ite_false, operand]
    rw [wordMagnitude]
  · let top := y.extractLsb' 32 32
    let masked := top ++ 0#32
    have sign : masked.msb = y.msb := by
      change (top ++ 0#32).msb = y.msb
      rw [BitVec.msb_append]
      change (y.extractLsb' 32 32).msb = y.msb
      rw [BitVec.msb_extractLsb']
      rfl
    change ((if signed && y.msb then -masked else masked).toNat =
      2^(if signed && y.msb then -masked else masked).toNat.log2) ↔
      (if signed then top.toInt else (top.toNat : Int)).natAbs =
        2^(if signed then top.toInt else (top.toNat : Int)).natAbs.log2
    rw [← sign, wordMagnitude]
    have scale : (if signed then masked.toInt else (masked.toNat : Int)).natAbs =
        2^32 * (if signed then top.toInt else (top.toNat : Int)).natAbs := by
      cases signed
      · change ((masked.toNat : Int)).natAbs = 2^32 * ((top.toNat : Int)).natAbs
        rw [Int.natAbs_natCast, Int.natAbs_natCast]
        change (top ++ 0#32).toNat = _
        rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_zero, Nat.add_zero]
        exact Nat.mul_comm ..
      · change (top ++ 0#32).toInt.natAbs = 2^32 * top.toInt.natAbs
        rw [BitVec.toInt_append_zero, Int.natAbs_mul, Int.natAbs_pow]
        rfl
    rw [scale, powerScale]

/-- **Source:** Russinoff §19.2, signed input transform of Lemma 19.9.
**Statement:** Both the minimum signed integer and minus eight are accepted; minus twelve and zero are rejected.
**Proof:** Evaluate the six-stage formula at each example input.
**Formalization:** The negative inputs use two's-complement words. -/
example : isPower64 (BitVec.ofInt 64 (-2^63)) true = true ∧
    isPower64 (BitVec.ofInt 64 (-8)) true = true ∧
    isPower64 (BitVec.ofInt 64 (-12)) true = false ∧ isPower64 0 false = false := by
  decide +kernel

end FormalArithmetic.Datapath.IntegerDivision
