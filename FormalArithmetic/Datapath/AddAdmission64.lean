import FormalArithmetic.Datapath.ScheduledAdd64

/-!
# Admitting binary64 words to the near and far adder

The adder needs to know which operand may be shifted right without
changing the sign of a difference. Consider the largest subnormal and
the smallest normal. Their exponent fields differ by one, yet the low
significand bits of both have the same weight. Restoring the normal's
leading one makes it clear which magnitude is larger. Chapter 17
generalizes this comparison by ordering the effective exponents first,
then comparing significands in case of a tie. The larger magnitude
remains on the unshifted port.

The internal significands are 106 bits wide so that the finite multiplier can
supply more than binary64 precision. A plain binary64 operand restores its
leading bit and appends 53 zeros. The adder appends one more zero before
alignment, leaving room for an exact one-bit shift on a near subtraction.
-/

set_option autoImplicit false

namespace FormalArithmetic.Datapath.AddAdmission64

open FormalArithmetic.Float FormalArithmetic.ISA
open NearFar64

/-- **Source:** Russinoff §§17.1–17.2, before magnitude comparison.
**Definition:** Input sign, biased exponent and restored 106-bit significand.
**Rationale:** Binary64 and a numerical product handoff can share the two adder ports.
**Formalization:** Exponent fields zero and one have the same effective value. -/
structure Operand where
  negative : Bool
  exponent : Nat
  significand : BitVec 106
  deriving DecidableEq

/-- **Source:** Russinoff §17.1, input significand bounds.
**Definition:** An operand above the lowest effective exponent has its leading bit set.
**Rationale:** An operand at a strictly larger exponent then has larger magnitude.
**Formalization:** The lowest binade also admits subnormal inputs and zero. -/
def Operand.Normalized (a : Operand) : Prop :=
  1 < a.exponent → 2^105 ≤ a.significand.toNat

/-- **Source:** Russinoff §§17.1–17.2, input scaling.
**Definition:** Signed value on the grid of the padded significand.
**Rationale:** The exponent is a biased field, shared by fields zero and one on the lowest grid.
**Formalization:** Use the adder's 108-bit padding and low-bit scale. -/
def Operand.value (a : Operand) : Rat :=
  signed a.negative ((padded a.significand).toNat * binaryScale (NearFar64.unitExponent a.exponent))

private abbrev eff (x : Operand) := max 1 x.exponent

private def before (a b : Operand) : Prop :=
  eff a < eff b ∨ (eff a = eff b ∧ a.significand.toNat ≤ b.significand.toNat)

private instance (a b : Operand) : Decidable (before a b) := by unfold before; infer_instance

private def ports (large small : Operand) : Inputs :=
  ⟨large.significand, small.significand, eff large - eff small, large.exponent,
    large.negative ^^ small.negative, large.negative⟩

/-- **Source:** Russinoff §§17.1–17.2, magnitude ordering and alignment distance.
**Definition:** Select the unshifted port by effective exponent and then unsigned significand.
**Rationale:** Opposite signs select subtraction and the larger operand supplies the sign.
**Formalization:** Ties select the second operand as the unshifted one. The final zero-sign rule is separate. -/
def prepare (a b : Operand) : Inputs := if before a b then ports b a else ports a b

private theorem padded_nat (v : BitVec 106) : (padded v).toNat = 2*v.toNat := by
  rw [padded, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  have h := v.isLt
  simp only [Nat.reducePow] at h ⊢
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ports_ordered (l s : Operand) (hn : l.Normalized) (order : before s l) :
    0 ≤ magnitude (ports l s) := by
  let d := eff l - eff s
  have bound : s.significand.toNat ≤ l.significand.toNat * 2^d := by
    obtain lt | ⟨eq, cmp⟩ := order
    · have nd : 1 ≤ d := by dsimp [d]; omega
      have field : 1 < l.exponent := by dsimp [eff] at lt; omega
      have norm := hn field
      have small := s.significand.isLt
      have pow := Nat.pow_le_pow_right (by decide : 0 < 2) nd
      have gt := Nat.mul_le_mul_left l.significand.toNat pow
      simp only [Nat.pow_one] at gt
      omega
    · simpa [d, eq] using cmp
  have den : 0 < ((2^d : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.two_pow_pos _)
  have rat : ((padded s.significand).toNat : Rat) / ((2^d : Nat) : Rat) ≤ (padded l.significand).toNat := by
    apply Rat.not_lt.mp
    intro c
    have gt := (Rat.lt_div_iff den).mp c
    rw [← Rat.natCast_mul, Rat.natCast_lt_natCast, padded_nat, padded_nat, Nat.mul_assoc] at gt
    omega
  change 0 ≤ if l.negative ^^ s.negative then (padded l.significand).toNat - ((padded s.significand).toNat : Rat) / ((2^d : Nat) : Rat)
    else (padded l.significand).toNat + ((padded s.significand).toNat : Rat) / ((2^d : Nat) : Rat)
  have nonneg := Rat.mul_nonneg (Rat.natCast_nonneg (a := (padded s.significand).toNat)) (Rat.le_of_lt (Rat.inv_pos.mpr den))
  split
  · grind
  · exact Rat.add_nonneg Rat.natCast_nonneg nonneg

private theorem ports_value (l s : Operand) (le : eff s ≤ eff l) :
    let p := ports l s
    (alignAdd (referenceOperands p).1 (referenceOperands p).2).value = l.value + s.value := by
  have ex : NearFar64.unitExponent l.exponent - ((eff l - eff s : Nat) : Int) = NearFar64.unitExponent s.exponent := by
    dsimp [NearFar64.unitExponent,eff] at le ⊢
    omega
  have sign : (l.negative ^^ (l.negative ^^ s.negative)) = s.negative := by simp
  dsimp only
  rw [alignAdd_correct]
  simp only [referenceOperands, ports, ex, sign]
  have value (x : Operand) :
      (⟨if x.negative then -((padded x.significand).toNat : Int) else (padded x.significand).toNat,
        NearFar64.unitExponent x.exponent⟩ : Dyadic).value = x.value := by
    cases sn : x.negative <;> simp [Operand.value, Dyadic.value, NearFar64.signed, sn, Rat.intCast_natCast, Rat.neg_mul]
  exact congr (congrArg (· + ·) (value l)) (value s)

/-- **Source:** Russinoff §§17.1–17.3 and §17.7.
**Statement:** Preparing normalized inputs orders their magnitudes, supplies a legal distance and leading bit, and preserves their signed sum.
**Proof:** At different effective exponents the large leading bit exceeds any lower significand after alignment. At the same exponent the significand comparison decides the order.
**Formalization:** All four conclusions feed the scheduled near/far adder theorem. -/
theorem prepare_correct (a b : Operand) (ha : a.Normalized) (hb : b.Normalized) :
    let p := prepare a b
    0 ≤ magnitude p ∧ p.distance < max 1 p.exponent ∧
    (1 < p.exponent → 2^105 ≤ p.large.toNat) ∧
    (alignAdd (referenceOperands p).1 (referenceOperands p).2).value = a.value + b.value := by
  have prep (l s : Operand) (hn : l.Normalized) (order : before s l) :
      let p := ports l s
      0 ≤ magnitude p ∧ p.distance < max 1 p.exponent ∧
        (1 < p.exponent → 2^105 ≤ p.large.toNat) ∧
        (alignAdd (referenceOperands p).1 (referenceOperands p).2).value = l.value + s.value := by
    have le : eff s ≤ eff l := by unfold before at order; omega
    exact ⟨ports_ordered l s hn order, by dsimp [ports,eff]; omega, hn, ports_value l s le⟩
  unfold prepare
  split
  · next order =>
      simpa only [Rat.add_comm b.value a.value] using prep b a hb order
  · next order =>
      apply prep a b ha
      unfold before at *
      omega

/-- **Source:** Russinoff Theorem 17.1, two-cycle numerical path.
**Statement:** At the second edge and thereafter the prepared adder returns the rounded encoding and status of the original sum.
**Proof:** Use the ordering and value contracts to discharge the scheduled adder's admission conditions.
**Formalization:** The caller supplies FPSCR and the sign for an exact zero. -/
theorem preparedObservation_correct (r : BitVec 32) (z : Bool) (a b : Operand)
    (ha : a.Normalized) (hb : b.Normalized) (extra : Nat) :
    encodedObservation r z (prepare a b) (extra+2) =
      some (.inr (Arm.finish .double r z (a.value+b.value))) := by
  obtain ⟨ordered, distance, norm, value⟩ := prepare_correct a b ha hb
  rw [encodedObservation_normalized r z _ extra ordered distance norm, value]


/-!
## From architectural fields to the adder port

For a binary64 normal the exponent field is its low-bit weight plus 1075.
For a subnormal the fixed low-bit weight is $-1074$, and the effective
exponent is one. A zero has a zero coefficient. Its input sign still
matters for choosing the result of exact cancellation.

Before decoding, the architecture flushes each subnormal input to signed
zero when FZ is set and records IDC in FPSCR. Both effective words then
enter the same finite datapath. An infinity or NaN uses the architectural
exception path, which resolves NaN priority and invalid infinity additions.
-/

/-- **Source:** Russinoff §§17.1–17.2, binary64 input preparation.
**Definition:** Map a decoded finite operand to the adder's 106-bit port by appending 53 zero bits.
**Rationale:** The leading bit and fraction occupy the high half of the port.
**Formalization:** Normal inputs recover the biased exponent from their low-bit weight; subnormal and zero inputs use field zero. -/
def fromFinite (x : Finite64) : Operand :=
  ⟨x.sign, if x.leading then (x.exponent+1075).toNat else 0,
    BitVec.cons x.leading x.fraction ++ (0 : BitVec 53)⟩

private theorem fromFinite_sig (x : Finite64) :
    (fromFinite x).significand.toNat = significand53 x.fraction x.leading * 2^53 := by
  rw [fromFinite, BitVec.toNat_append_eq_mul_add, BitVec.toNat_cons', Nat.shiftLeft_eq]
  cases x.leading <;> simp [significand53, restoreSignificand, Nat.add_comm]

/-- **Source:** Russinoff §17.1, numerical input conditions.
**Statement:** Every port constructed from a finite decode has the required leading bit above the lowest effective exponent.
**Proof:** An exponent above one requires an asserted leading-bit flag; the bit then occupies column 105.
**Formalization:** This structural bound holds independently of the decoded low-bit weight. -/
theorem fromFinite_normalized (x : Finite64) : (fromFinite x).Normalized := by
  intro hi
  rw [fromFinite_sig]
  cases leading : x.leading
  · simp [fromFinite, leading] at hi
  · simp only [significand53, restoreSignificand, ite_true]
    omega

private theorem grid_value (x : Finite64) :
    (fromFinite x).value = signed x.sign ((significand53 x.fraction x.leading : Rat) *
      binaryScale ((max 1 (fromFinite x).exponent : Int)-1075)) := by
  unfold Operand.value
  rw [padded_nat, fromFinite_sig]
  unfold NearFar64.unitExponent
  have product : 2*(significand53 x.fraction x.leading * 2^53) =
      significand53 x.fraction x.leading * 2^54 := by omega
  rw [product, Rat.natCast_mul]
  have scale : ((2^54 : Nat) : Rat) = binaryScale 54 := by decide +kernel
  rw [scale, Rat.mul_assoc, ← binaryScale_add]
  rw [show 54 + (max 1 ((fromFinite x).exponent : Int) - 1129) = max 1 ((fromFinite x).exponent : Int) - 1075 by omega]
  rfl

/-- **Source:** Russinoff §§17.1–17.2 and Chapter 5 finite decoding.
**Statement:** Preparing a successfully decoded binary64 operand preserves its signed numerical value.
**Proof:** The two padding shifts move the binary grid by 54 places. For a normal the biased field is recovered exactly; subnormals use their fixed low-bit weight.
**Formalization:** Signed zeros retain their sign on the input port. -/
theorem fromFinite_correct (f : Fields doubleFormat) (x : Finite64) (ok : finite64 f = some x) :
    (fromFinite x).value = x.value ∧ (fromFinite x).negative = x.sign := by
  refine ⟨?_, rfl⟩
  rw [grid_value]
  have same (v : Finite64) (e : Int) (h : (max 1 (fromFinite v).exponent : Int)-1075=e)
      (hv : v.exponent=e) :
      signed v.sign ((significand53 v.fraction v.leading : Rat)*binaryScale ((max 1 (fromFinite v).exponent : Int)-1075)) = v.value := by
    rw [h, Finite64.value, hv]
    cases v.sign <;> simp [signed, Rat.neg_mul]
  unfold finite64 at ok
  split at ok <;> first | contradiction | cases ok
  · cases f.negative <;> simp [signed, Finite64.value, significand53, restoreSignificand]
  · exact same _ (-1074) rfl rfl
  · next normal =>
      have en : f.exponent ≠ 0 := by
        intro zero
        simp only [classify, zero, ite_true, show doubleFormat.explicit = false by rfl, Bool.false_and, Bool.false_eq_true, ite_false] at normal
        split at normal <;> contradiction
      have pos : 0 < f.exponent.toNat := Nat.pos_of_ne_zero (fun h => en (BitVec.eq_of_toNat_eq h))
      apply same _ _ _ rfl
      simp only [fromFinite, ite_true]
      omega

/-- **Source:** Russinoff §§17.1–17.7, complete FADD dispatch.
**Definition:** Sample the adder at cycle zero, after alignment, or after rounding, starting with two encoded binary64 operands.
**Rationale:** Finite post-flush words pass through both hardware stages. NaN and infinity handling supplies its architectural result at the second edge.
**Formalization:** A special case has no numerical first-cycle packet. The final observation includes the updated FPSCR. -/
def addObservation (r : BitVec 32) (a b : BitVec doubleFormat.width) (cycle : Nat) :
    Option (StageOne ⊕ Option (Arm.Result doubleFormat)) :=
  let first := Arm.effectiveInput .double r a
  let second := Arm.effectiveInput .double first.2 b
  match finite64 (unpackFields first.1), finite64 (unpackFields second.1) with
  | some x, some y =>
    encodedObservation second.2 (Arm.sumZeroSign second.2 x.sign y.sign) (prepare (fromFinite x) (fromFinite y)) cycle
  | _, _ => if cycle < 2 then none else some (.inr (Arm.binary .double .add r a b))

/-- **Source:** Russinoff §§17.2–17.5, first-cycle output.
**Statement:** For two finite effective operands, the first edge exposes the prepared arithmetic packet.
**Proof:** Resolve both finite decodes at the admission boundary.
**Formalization:** The packet is shared with the normalized two-cycle correctness theorem. -/
theorem addObservation_first (r : BitVec 32) (a b : BitVec doubleFormat.width) (x y : Finite64)
    (ha : finite64 (unpackFields (Arm.effectiveInput .double r a).1) = some x)
    (hb : finite64 (unpackFields (Arm.effectiveInput .double (Arm.effectiveInput .double r a).2 b).1) = some y) :
    addObservation r a b 1 = some (.inl (firstCycle (prepare (fromFinite x) (fromFinite y)))) := by
  simp only [addObservation, ha, hb, encodedObservation]

/-- **Source:** Russinoff Theorem 17.1, FADD.
**Statement:** For all input words and FPSCR settings, the second and later observations return the Arm binary64 sum and status.
**Proof:** The prepared datapath preserves finite effective operands, while the exception path shares the architectural handling of infinities and NaNs.
**Formalization:** Input flushing, the rounding mode, directed zero signs and cumulative flags are included. -/
theorem addObservation_correct (r : BitVec 32) (a b : BitVec doubleFormat.width) (extra : Nat) :
    addObservation r a b (extra+2) = some (.inr (Arm.binary .double .add r a b)) := by
  let first := Arm.effectiveInput .double r a
  let second := Arm.effectiveInput .double first.2 b
  unfold addObservation
  dsimp only
  cases ha : finite64 (unpackFields first.1) with
  | none => simp
  | some x =>
    cases hb : finite64 (unpackFields second.1) with
    | none => simp
    | some y =>
      have ar := Arm.binary_add_effective .double r a b x.sign y.sign x.value y.value
        (finite64_sound _ _ ha) (finite64_sound _ _ hb)
      dsimp only
      rw [preparedObservation_correct _ _ _ _ (fromFinite_normalized _) (fromFinite_normalized _) extra,
        (fromFinite_correct _ _ ha).1, (fromFinite_correct _ _ hb).1, ar]

/-- **Source:** Russinoff §§17.1 and 17.6, exact cancellation.
**Statement:** Adding opposite units under round-toward-negative returns the negative-zero encoding.
**Proof:** Evaluate both arithmetic stages and the signed-zero rule in Lean's kernel.
**Formalization:** The status retains the original rounding mode without a new exception. -/
example : addObservation 0x00800000 0x3ff0000000000000 0xbff0000000000000 2 =
    some (.inr (some ⟨0x8000000000000000, 0x00800000⟩)) := by decide +kernel

/-- **Source:** Russinoff §14.1 and §17.1, flushed addend.
**Statement:** Under FZ, adding the smallest positive subnormal and negative zero sets IDC and returns positive zero in nearest-even mode.
**Proof:** Evaluate operand processing and the two finite arithmetic stages in the kernel.
**Formalization:** The updated status retains FZ and sets bit 7. -/
example : addObservation 0x01000000 1 0x8000000000000000 2 =
    some (.inr (some ⟨0, 0x01000080⟩)) := by decide +kernel

end FormalArithmetic.Datapath.AddAdmission64
