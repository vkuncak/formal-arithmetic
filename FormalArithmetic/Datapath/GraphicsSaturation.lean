import FormalArithmetic.Datapath.GraphicsInput
import FormalArithmetic.Float.EncodeRounded

/-!
# Saturation of the graphics scale

A 32-bit scale input can request a shift of billions of places. A small
shifter suffices once the circuit can prove that going any farther in the
same direction leaves the rounded encoding unchanged. The endpoints follow
from the operands. Binary32 values are multiples of the smallest subnormal,
$2^{-149}$. Therefore a nonzero exact fused sum has magnitude at least
$2^{-298}$. The product and addend also have an absolute upper bound
well below $2^{260}$. The saturated positive shift is at least 511
before accounting for operand values, so even the smallest nonzero
exact sum will overflow. At the negative limit, shifting by −512
makes even the largest sum smaller than half a subnormal unit.

The original and saturated shifts preserve the sign. In the overflow
range the rounding mode and sign alone determine whether the output
is infinity or the largest finite encoding. Below half a subnormal
unit they determine whether the output is signed zero or a subnormal
of magnitude one unit. An exact zero retains the cancellation sign
independently of the scale.
-/

set_option autoImplicit false

namespace FormalArithmetic.Datapath

open FormalArithmetic.Float

private theorem graphicsInput_exponents (fields : Fields singleFormat) (x : GraphicsInput)
    (decoded : decodeGraphicsInput fields = some x) :
    -149 ≤ x.exponent ∧ x.exponent ≤ 105 := by
  cases h : classify fields <;> simp only [decodeGraphicsInput, h, Option.some.injEq,
    reduceCtorEq] at decoded
  · subst x; change -149 ≤ (-149 : Int) ∧ -149 ≤ (105 : Int); decide
  · subst x; change -149 ≤ (-149 : Int) ∧ -149 ≤ (105 : Int); decide
  · subst x
    have hn : fields.exponent ≠ 0 := by
      intro he
      simp only [classify, he, ite_true, show singleFormat.explicit = false by rfl,
        Bool.false_and, Bool.false_eq_true, ite_false] at h
      split at h <;> contradiction
    have he0 : 0 < fields.exponent.toNat := by
      by_cases hp : 0 < fields.exponent.toNat
      · exact hp
      · exfalso
        apply hn
        apply BitVec.eq_of_toNat_eq
        change fields.exponent.toNat = 0
        omega
    have high := fields.exponent.isLt
    change fields.exponent.toNat < 256 at high
    change -149 ≤ (fields.exponent.toNat : Int) - 150 ∧ (fields.exponent.toNat : Int) - 150 ≤ 105
    omega

private theorem graphicsRationalScale_nat (n : Nat) : binaryScale (n : Int) = ((2^n : Nat) : Rat) := by
  simp [binaryScale, Rat.zpow_natCast]

private theorem graphicsInput_grid (fields : Fields singleFormat) (x : GraphicsInput)
    (decoded : decodeGraphicsInput fields = some x) :
    ∃ n : Int, x.value = (n : Rat) * binaryScale (-149) := by
  have lo := (graphicsInput_exponents fields x decoded).1
  let k := (x.exponent + 149).toNat
  have rebase : x.exponent = (k : Int) + (-149) := by
    dsimp [k]
    omega
  let n := (graphicsOperand x.coefficient x.negative x.exponent).coefficient
  refine ⟨n * (2^k : Nat), ?_⟩
  change (n : Rat) * binaryScale x.exponent = _
  rw [rebase, binaryScale_add, graphicsRationalScale_nat, Rat.intCast_mul, Rat.mul_assoc,
    Rat.intCast_natCast]

private theorem graphicsCastAbs (n : Int) : (n : Rat).abs = (n.natAbs : Rat) := by
  by_cases h : 0 ≤ n
  · rw [Rat.abs_of_nonneg (Rat.intCast_nonneg.mpr h)]
    exact_mod_cast Int.eq_natAbs_of_nonneg h
  · have lo := Int.le_of_lt (Int.lt_of_not_ge h)
    rw [Rat.abs_of_nonpos (Rat.intCast_nonpos.mpr lo)]
    have e := Int.eq_neg_natAbs_of_nonpos lo
    have he := congrArg (fun j : Int => (j : Rat)) e
    simp only [Rat.intCast_neg, Rat.intCast_natCast] at he
    rw [he, Rat.neg_neg]

private theorem graphicsInput_upper (fields : Fields singleFormat) (x : GraphicsInput)
    (decoded : decodeGraphicsInput fields = some x) :
    x.value.abs < binaryScale 129 := by
  have high := (graphicsInput_exponents fields x decoded).2
  change ((if x.negative then -(x.coefficient.toNat : Int) else x.coefficient.toNat : Int) *
    binaryScale x.exponent : Rat).abs < binaryScale 129
  rw [abs_mul_binaryScale, graphicsCastAbs]
  have coeff : (if x.negative then -(x.coefficient.toNat : Int) else x.coefficient.toNat).natAbs =
      x.coefficient.toNat := by cases x.negative <;> simp
  rw [coeff, show (129 : Int) = (24 : Nat) + (105 : Int) by decide, binaryScale_add,
    graphicsRationalScale_nat]
  have bounded := Rat.natCast_lt_natCast.mpr x.coefficient.isLt
  exact Std.lt_of_lt_of_le (Rat.mul_lt_mul_of_pos_right bounded (binaryScale_pos x.exponent))
    (Rat.mul_le_mul_of_nonneg_left (binaryScale_le _ _ high) Rat.natCast_nonneg)

private theorem graphicsRatAbs_mul (a b : Rat) : (a * b).abs = a.abs * b.abs := by
  by_cases ha : 0 ≤ a
  · rw [Rat.abs_of_nonneg ha]
    by_cases hb : 0 ≤ b
    · rw [Rat.abs_of_nonneg hb, Rat.abs_of_nonneg (Rat.mul_nonneg ha hb)]
    · have bn := Rat.le_of_lt (Rat.not_le.mp hb)
      have hmul : a * b ≤ 0 := by
        simpa using Rat.mul_le_mul_of_nonneg_left bn ha
      rw [Rat.abs_of_nonpos hmul, Rat.abs_of_nonpos bn, Rat.mul_neg]
  · have an := Rat.le_of_lt (Rat.not_le.mp ha)
    have ap : 0 ≤ -a := by simpa using Rat.le_of_lt (Rat.neg_lt_neg (Rat.not_le.mp ha))
    have move : (a * b).abs = (-a * b).abs := by rw [Rat.neg_mul, Rat.abs_neg]
    rw [move, Rat.abs_of_nonpos an]
    by_cases hb : 0 ≤ b
    · rw [Rat.abs_of_nonneg hb, Rat.abs_of_nonneg (Rat.mul_nonneg ap hb)]
    · have bn := Rat.le_of_lt (Rat.not_le.mp hb)
      have np : (-a) * b ≤ 0 := by simpa using Rat.mul_le_mul_of_nonneg_left bn ap
      rw [Rat.abs_of_nonpos np, Rat.abs_of_nonpos bn, Rat.mul_neg]

private theorem graphicsAbs_lt (x limit : Rat) :
    x.abs < limit ↔ -limit < x ∧ x < limit := by
  by_cases h : 0 ≤ x
  · rw [Rat.abs_of_nonneg h]
    constructor
    · intro hp; exact ⟨by grind, hp⟩
    · exact And.right
  · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp h))]
    constructor
    · intro hp; exact ⟨by grind, by grind⟩
    · intro hp; grind

private theorem graphicsScale_succ (e : Int) :
    binaryScale (e + 1) = binaryScale e + binaryScale e := by
  rw [binaryScale_add, show binaryScale 1 = (1 : Rat) + 1 by decide +kernel, Rat.mul_add, Rat.mul_one]

private theorem graphicsScale_lt (a b : Int) (h : a < b) : binaryScale a < binaryScale b := by
  apply Std.lt_of_lt_of_le _ (binaryScale_le (a + 1) b (by omega))
  rw [graphicsScale_succ]
  simpa only [Rat.add_zero] using (Rat.add_lt_add_left (c := binaryScale a)).mpr (binaryScale_pos a)

private theorem graphicsAdd_lt (a b c d : Rat) (h : a < b) (k : c < d) :
    a + c < b + d := Std.lt_trans (Rat.add_lt_add_right.mpr h) (Rat.add_lt_add_left.mpr k)

private theorem graphicsFused_upper (af bf cf : Fields singleFormat) (x y z : GraphicsInput)
    (ha : decodeGraphicsInput af = some x) (hb : decodeGraphicsInput bf = some y)
    (hc : decodeGraphicsInput cf = some z) :
    (x.value * y.value + z.value).abs < binaryScale 260 := by
  have pBound : (x.value * y.value).abs < binaryScale 258 := by
    rw [graphicsRatAbs_mul, show (258 : Int) = 129 + 129 by decide, binaryScale_add]
    have first := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt (graphicsInput_upper af x ha))
      (Rat.abs_nonneg (x := y.value))
    have second := Rat.mul_lt_mul_of_pos_left (graphicsInput_upper bf y hb) (binaryScale_pos 129)
    exact Std.lt_of_le_of_lt first second
  have ⟨pl, ph⟩ := (graphicsAbs_lt _ _).mp pBound
  have ⟨cl, ch⟩ := (graphicsAbs_lt _ _).mp (graphicsInput_upper cf z hc)
  have cap : binaryScale 258 + binaryScale 129 < binaryScale 260 := by
    apply Std.lt_of_le_of_lt (Rat.add_le_add_left.mpr (binaryScale_le 129 258 (by decide)))
    rw [← graphicsScale_succ]
    exact graphicsScale_lt 259 260 (by decide)
  apply (graphicsAbs_lt _ _).mpr
  constructor
  · have lower := graphicsAdd_lt _ _ _ _ pl cl
    have negCap : -binaryScale 260 < -binaryScale 258 + -binaryScale 129 := by
      rw [← Rat.neg_add]
      exact Rat.neg_lt_neg cap
    exact Std.lt_trans negCap lower
  · exact Std.lt_trans (graphicsAdd_lt _ _ _ _ ph ch) cap

private theorem graphicsFused_lower (af bf cf : Fields singleFormat) (x y z : GraphicsInput)
    (ha : decodeGraphicsInput af = some x) (hb : decodeGraphicsInput bf = some y)
    (hc : decodeGraphicsInput cf = some z) (nz : x.value * y.value + z.value ≠ 0) :
    binaryScale (-298) ≤ (x.value * y.value + z.value).abs := by
  obtain ⟨a, ea⟩ := graphicsInput_grid af x ha
  obtain ⟨b, eb⟩ := graphicsInput_grid bf y hb
  obtain ⟨c, ec⟩ := graphicsInput_grid cf z hc
  let n := a * b + c * (2^149 : Nat)
  have val : x.value * y.value + z.value = (n : Rat) * binaryScale (-298) := by
    rw [ea, eb, ec]
    simp only [n, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, Rat.add_mul]
    have cp : (c : Rat) * (2^149 : Nat) * binaryScale (-298) = (c : Rat) * binaryScale (-149) := by
      rw [← graphicsRationalScale_nat, Rat.mul_assoc, ← binaryScale_add]
      rfl
    rw [cp]
    congr 1
    rw [Rat.mul_assoc, ← Rat.mul_assoc (binaryScale (-149)), Rat.mul_comm (binaryScale (-149)) (b : Rat),
      Rat.mul_assoc (b : Rat), ← binaryScale_add, ← Rat.mul_assoc]
    rfl
  rw [val, abs_mul_binaryScale, graphicsCastAbs]
  have nn : n ≠ 0 := by intro h; apply nz; simp [val, h]
  have na : 1 ≤ n.natAbs := by omega
  simpa using Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr na)
    (Rat.le_of_lt (binaryScale_pos (-298)))

private theorem graphicsScale_sign (x : Rat) (e : Int) :
    (x * binaryScale e < 0) ↔ x < 0 :=
  Rat.mul_neg_iff_of_pos_right (binaryScale_pos _)

private theorem graphicsScale_nonzero (x : Rat) (e : Int) (h : x ≠ 0) :
    x * binaryScale e ≠ 0 :=
  fun hz => (Rat.mul_eq_zero.mp hz).elim h (Rat.ne_of_gt (binaryScale_pos _))

/-- **Source:** Russinoff Theorem 22.1(b), graphics overflow.
**Definition:** Select signed infinity or the largest finite magnitude.
**Rationale:** The directed modes may saturate instead of returning infinity.
**Formalization:** The sign is the normalized sum sign. -/
def graphicsOverflowResult (mode : RoundingMode) (negative : Bool) : Option (BitVec 32) :=
  if mode == .towardZero ||
    (mode == .towardNegative && !negative) || (mode == .towardPositive && negative)
  then (encodeFinite singleFormat negative
    (if negative then -ISA.Arm.maxNormal singleFormat else ISA.Arm.maxNormal singleFormat)).map packFields
  else some (packFields (infinityFields singleFormat negative))

/-- **Source:** Russinoff Theorem 22.1(b), certain overflow.
**Statement:** An input at or above the next binade past binary32 always
uses the overflow endpoint.
**Proof:** Even the smallest rounded result in that binade exceeds the last
normal binary32 value.
**Formalization:** The chosen word depends on the rounding mode and sum sign. -/
theorem graphicsRound_large (mode : RoundingMode) (z : Bool) (u : Rat)
    (hu : binaryScale 128 ≤ u.abs) :
    graphicsRound mode z u = graphicsOverflowResult mode (decide (u < 0)) := by
  have nz : u ≠ 0 := by
    intro he
    rw [he, Rat.abs_zero] at hu
    exact (Rat.not_lt.mpr hu) (binaryScale_pos _)
  have normal : ¬u.abs < binaryScale (ISA.Arm.minNormalExponent singleFormat) := by
    apply Rat.not_lt.mpr
    exact Rat.le_trans (binaryScale_le _ _ (by decide +kernel)) hu
  have exponent : 128 ≤ binaryExponent u := by
    by_cases hi : 128 ≤ binaryExponent u
    · exact hi
    · have h := binaryScale_le (binaryExponent u + 1) 128 (by omega)
      exact False.elim ((Rat.not_lt.mpr hu) (Std.lt_of_lt_of_le (binaryExponent_bounds u nz).2 h))
  have maxBound : ISA.Arm.maxNormal singleFormat < binaryScale 128 := by
    change ((2^24 - 1 : Nat) : Rat) * binaryScale 104 < binaryScale 128
    rw [show (128 : Int) = ((24 : Nat) : Int) + 104 by decide, binaryScale_add, graphicsRationalScale_nat]
    exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr (by decide)) (binaryScale_pos _)
  have overflow : ISA.Arm.maxNormal singleFormat <
      (roundPrecision mode singleFormat.precision u).value.abs :=
    Std.lt_of_lt_of_le maxBound (Rat.le_trans (binaryScale_le _ _ exponent)
      (roundPrecision_abs_base mode 24 (by decide) u nz))
  rw [graphicsRound]
  erw [ite_eq_right nz, ite_eq_right normal, ite_eq_left overflow]
  rfl

/-- **Source:** Russinoff Theorem 22.1(c), graphics tiny bypass.
**Definition:** Select signed zero or the least nonzero subnormal using only
the result sign and the rounding mode.
**Rationale:** A nonzero magnitude below half the subnormal step has guard zero and sticky one.
**Formalization:** The sign is preserved even when the selected magnitude is zero. -/
def graphicsTinyResult (mode : RoundingMode) (negative : Bool) : Option (BitVec 32) :=
  let inc := roundIncrement mode negative false false true
  let mag := (inc.toNat : Rat) * binaryScale (-149)
  (encodeFinite singleFormat negative (if negative then -mag else mag)).map packFields

/-- **Source:** Russinoff Theorem 22.1(c), early tiny graphics result.
**Statement:** A nonzero exact result strictly below half the subnormal step
rounds through the tiny bypass in every graphics rounding mode.
**Proof:** The sign and sticky contribution remain, while retained and guard
bits are both zero.
**Formalization:** This is an output-word identity, including the sign of a zero. -/
theorem graphicsRound_small (mode : RoundingMode) (z : Bool) (u : Rat) (nz : u ≠ 0)
    (hu : u.abs < binaryScale (-150)) :
    graphicsRound mode z u = graphicsTinyResult mode (decide (u < 0)) := by
  let t := binaryScale (-149)
  let n := decide (u < 0)
  let a := u.abs / t
  have normal : u.abs < binaryScale (ISA.Arm.minNormalExponent singleFormat) :=
    Std.lt_of_lt_of_le hu (binaryScale_le _ _ (by decide +kernel))
  have ratio : a < (1 / 2 : Rat) := by
    apply (Rat.div_lt_iff (binaryScale_pos (-149))).mpr
    rw [show (1 / 2 : Rat) = binaryScale (-1) by decide +kernel, ← binaryScale_add]
    exact hu
  have ratioPos : 0 < a := by
    unfold a t
    rw [Rat.div_def]
    exact Rat.mul_pos (Rat.abs_pos_iff.mpr nz) (Rat.inv_pos.mpr (binaryScale_pos _))
  have index : a.floor = 0 := by
    have lo : (0 : Int) ≤ a.floor := Rat.le_floor_iff.mpr (Rat.le_of_lt ratioPos)
    have hi : a.floor < (1 : Int) :=
      Rat.floor_lt_iff.mpr (Std.lt_trans ratio (by decide +kernel : (1 / 2 : Rat) < 1))
    omega
  have tail : guardSticky a = (false, true) := by
    simp [guardSticky, Rat.not_le.mpr ratio, Rat.ne_of_gt ratioPos]
  have absChoose : (if n then -u else u) = u.abs := by
    by_cases neg : u < 0
    · simp [n, neg, Rat.abs_of_nonpos (Rat.le_of_lt neg)]
    · simp [n, neg, Rat.abs_of_nonneg (Rat.not_lt.mp neg)]
  have rounded : (roundDenormal mode singleFormat.precision
      (ISA.Arm.minNormalExponent singleFormat) u).value =
      (if n then -((roundIncrement mode n false false true).toNat * t)
        else (roundIncrement mode n false false true).toNat * t) := by
    change (roundGrid mode t u).value = _
    simp only [roundGrid]
    rw [show (if decide (u < 0) then -u else u) = u.abs from absChoose,
      show (u.abs / t).floor = 0 from index]
    simp only [Rat.intCast_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero,
      show guardSticky (u.abs / t) = (false, true) from tail, Int.zero_add]
    rfl
  rw [graphicsRound]
  erw [ite_eq_right nz, ite_eq_left normal, rounded]
  rfl

private theorem graphicsRound_scale_equiv (mode : RoundingMode) (negativeZero : Bool)
    (a b c : Fields singleFormat) (x y z : GraphicsInput)
    (ha : decodeGraphicsInput a = some x) (hb : decodeGraphicsInput b = some y)
    (hc : decodeGraphicsInput c = some z) (enabled : Bool) (requested : Int) :
    graphicsRound mode negativeZero
        ((x.value * y.value + z.value) * binaryScale (graphicsScaleControl enabled requested a b c).effective) =
      graphicsRound mode negativeZero
        ((x.value * y.value + z.value) * binaryScale (if enabled then requested else 0)) := by
  by_cases within : enabled = true → -512 ≤ requested ∧ requested ≤ 511
  · rw [graphicsScaleControl_unsaturated _ _ _ _ _ within]
  have on : enabled = true := by cases enabled <;> simp_all
  subst enabled
  simp only [ite_true]
  let u := x.value * y.value + z.value
  let e := (graphicsScaleControl true requested a b c).effective
  change graphicsRound mode negativeZero (u * binaryScale e) =
    graphicsRound mode negativeZero (u * binaryScale requested)
  by_cases zero : u = 0
  · rw [zero, Rat.zero_mul, Rat.zero_mul]
  have sameSign : decide (u * binaryScale e < 0) = decide (u * binaryScale requested < 0) := by
    simp only [graphicsScale_sign]
  by_cases upper : 511 < requested
  · have expLarge (k : Int) (hk : 511 ≤ k) : binaryScale 128 ≤ (u * binaryScale k).abs := by
      rw [abs_mul_binaryScale]
      have lo := graphicsFused_lower a b c x y z ha hb hc zero
      have scaled := Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt (binaryScale_pos k))
      rw [← binaryScale_add] at scaled
      exact Rat.le_trans (binaryScale_le _ _ (by omega)) scaled
    rw [graphicsRound_large _ _ _ (expLarge e (graphicsScaleControl_above _ _ _ _ upper)),
      graphicsRound_large _ _ _ (expLarge requested (by omega)), sameSign]
  · have lower : requested < -512 := by
      simp only [forall_const] at within
      omega
    have expSmall (k : Int) (hk : k ≤ -512) : (u * binaryScale k).abs < binaryScale (-150) := by
      rw [abs_mul_binaryScale]
      have hi := graphicsFused_upper a b c x y z ha hb hc
      have scaled := Rat.mul_lt_mul_of_pos_right hi (binaryScale_pos k)
      rw [← binaryScale_add] at scaled
      exact Std.lt_of_lt_of_le scaled (binaryScale_le _ _ (by omega))
    have el : e ≤ -512 := Int.le_of_eq (graphicsScaleControl_below _ _ _ _ lower)
    rw [graphicsRound_small _ _ _ (graphicsScale_nonzero _ _ zero) (expSmall e el),
      graphicsRound_small _ _ _ (graphicsScale_nonzero _ _ zero) (expSmall requested (by omega)), sameSign]

/-- **Source:** Russinoff, §22.3, Lemma 22.4 and §22.4, Theorem 22.1's finite scaling case.
**Statement:** The encoded graphics FMA agrees with rounding the exact binary32 input
expression at the full requested signed scale, including both saturation branches.
**Proof:** Use finite decode, exact scaled addition, and the two extremes of finite
rounding. The exact fused expression remains on the product grid before scaling.
The clamped and original scales preserve its sign and round to the same extreme.
**Formalization:** The finite decoder remains an option, and exact zeros follow the
graphics rounding mode's cancellation sign convention. -/
theorem graphicsFMAWords_scale_correct (mode : Fin 6) (enabled : Bool) (a b c d : BitVec 32) :
    graphicsFMAWords mode enabled a b c d = (do
      let (sa, av) ← decodeFinite (unpackFields (f := singleFormat) a)
      let (sb, bv) ← decodeFinite (unpackFields (f := singleFormat) b)
      let (sc, cv) ← decodeFinite (unpackFields (f := singleFormat) c)
      let r := graphicsRoundingMode mode
      let negativeZero := if (sa ^^ sb) == sc then sc else r == .towardNegative
      graphicsRound r negativeZero ((av * bv + cv) * binaryScale (if enabled then d.toInt else 0))) := by
  simp only [graphicsFMAWords]
  rw [decodeGraphicsInput_agrees, decodeGraphicsInput_agrees, decodeGraphicsInput_agrees]
  cases ha : decodeGraphicsInput (unpackFields (f := singleFormat) a) with
  | none => rfl
  | some x =>
    cases hb : decodeGraphicsInput (unpackFields (f := singleFormat) b) with
    | none => rfl
    | some y =>
      cases hc : decodeGraphicsInput (unpackFields (f := singleFormat) c) with
      | none => rfl
      | some z =>
        change graphicsFMA mode _ _ _ _ _ _ _ _ _ _ _ = _
        rw [graphicsFMA_correct]
        exact graphicsRound_scale_equiv _ _ _ _ _ _ _ _ ha hb hc enabled d.toInt

/-!
## Work through both limits

Take $1\cdot1+0$. For shift 512, nearest-even returns infinity
(`0x7f800000`) and rounding toward zero returns the largest finite
encoding (`0x7f7fffff`). For shift −513, nearest-even returns positive
zero and rounding upward returns the smallest subnormal
(`0x00000001`). The same positive shift leaves $1\cdot1-1$ at zero.

```lean
import FormalArithmetic.Datapath.GraphicsSaturation
open FormalArithmetic.Datapath

def scaleHigh : BitVec 32 := 512
def scaleLow := BitVec.ofInt 32 (-513)
#eval graphicsFMAWords ⟨3, by decide⟩ true 0x3f800000 0x3f800000 0 scaleHigh
#eval graphicsFMAWords ⟨2, by decide⟩ true 0x3f800000 0x3f800000 0 scaleHigh
#eval graphicsFMAWords ⟨3, by decide⟩ true 0x3f800000 0x3f800000 0 scaleLow
#eval graphicsFMAWords ⟨0, by decide⟩ true 0x3f800000 0x3f800000 0 scaleLow
#eval graphicsFMAWords ⟨3, by decide⟩ true 0x3f800000 0x3f800000 0xbf800000 scaleHigh
```
-/

/-- **Source:** Russinoff Theorem 22.1(a)–(d), encoding the graphics result.
**Statement:** The graphics rounder returns an output word for every exact rational.
**Proof:** Zero and infinity are directly encoded. The finite grid supplies an
encoding for normal and tiny results, and the maximum magnitude encodes in
each saturating overflow case.
**Formalization:** The proof includes all six graphics rounding modes. -/
theorem graphicsRound_total (mode : RoundingMode) (z : Bool) (u : Rat) :
    ∃ w, graphicsRound mode z u = some w := by
  unfold graphicsRound
  dsimp only
  by_cases zero : u=0
  · erw [ite_eq_left zero]
    exact ⟨_,rfl⟩
  · erw [ite_eq_right zero]
    by_cases tiny : u.abs < binaryScale (ISA.Arm.minNormalExponent singleFormat)
    · erw [ite_eq_left tiny]
      obtain ⟨fields,enc⟩ := encode_roundDenormal singleFormat mode (decide (u<0)) u tiny
      exact ⟨packFields fields, by erw [enc]; rfl⟩
    · erw [ite_eq_right tiny]
      by_cases overflow : ISA.Arm.maxNormal singleFormat < (roundPrecision mode singleFormat.precision u).value.abs
      · erw [ite_eq_left overflow]
        by_cases sat : (mode == .towardZero ||
            (mode == .towardNegative && !decide (u<0)) ||
            (mode == .towardPositive && decide (u<0))) = true
        · erw [ite_eq_left sat]
          obtain ⟨fields,enc⟩ := encodeFinite_largest singleFormat (decide (u<0)) (decide (u<0))
          exact ⟨packFields fields, by erw [enc]; rfl⟩
        · erw [ite_eq_right sat]
          exact ⟨_,rfl⟩
      · erw [ite_eq_right overflow]
        obtain ⟨fields,enc⟩ := encode_roundPrecision_of_inRange singleFormat 24 (by decide)
          (by decide) mode (decide (u<0)) u (Rat.not_lt.mp tiny) (Rat.not_lt.mp overflow)
        exact ⟨packFields fields, by erw [enc]; rfl⟩

/-- **Source:** Russinoff Theorem 22.1, numerical input domain.
**Statement:** For any three numerical binary32 encodings and any signed scale,
the graphics FMA returns an output word.
**Proof:** Successful finite decoding reaches the exact rounded expression
through the scale-saturation contract. Its rounding path always encodes.
**Formalization:** The inputs may be normals, subnormals, or either signed zero. -/
theorem graphicsFMAWords_total (mode : Fin 6) (enabled : Bool) (a b c d : BitVec 32)
    (sa sb sc : Bool) (x y z : Rat)
    (ha : decodeFinite (unpackFields (f := singleFormat) a) = some (sa,x))
    (hb : decodeFinite (unpackFields (f := singleFormat) b) = some (sb,y))
    (hc : decodeFinite (unpackFields (f := singleFormat) c) = some (sc,z)) :
    ∃ w, graphicsFMAWords mode enabled a b c d = some w := by
  rw [graphicsFMAWords_scale_correct,ha,hb,hc]
  exact graphicsRound_total _ _ _

end FormalArithmetic.Datapath
