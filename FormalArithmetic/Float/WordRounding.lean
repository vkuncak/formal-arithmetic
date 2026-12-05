import FormalArithmetic.Float.Rounding
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Nat.Mod
import Init.Omega

/-!
# Rounding a fixed-point word

A shifter can discard dozens of low bits at once. The rounder still
needs to distinguish an exact tie from a value a single low bit above
it. Dropping $k$ low bits of an integer magnitude divides by $2^k$ and
leaves that distinction in the remainder.
The shift supplies the retained integer. For positive $k$, bit $k-1$
is the guard bit and sticky is the OR of bits below it. A zero-bit shift
discards nothing. The sign is carried separately and selects the direction
of rounding toward positive or negative infinity.

For example, dropping two bits from the magnitude 15 leaves a retained
index of 3 and the discarded bits `11`. Both guard and sticky are true.
Nearest-even returns the widened index 4, even if the stored word would
wrap at its original width.

## From a slice of wires to the increment

For an unsigned magnitude $M$ and a right shift of $k$ bits,
write $M=2^k q+t$ with $0\le t<2^k$. The retained wires encode $q$.
For $k>0$ the guard is the high bit of the discarded slice, so it
signals $t\ge 2^{k-1}$. The reduction OR across the rest of the slice
distinguishes an exact midpoint from a value above it. Adding one
at the retained position propagates a carry into higher bits.
The model's output index keeps that carry for the caller.

Consider $M=43=101011_2$ with a three-bit shift. The retained part
is $101_2=5$ and the tail is $011_2$. The guard is zero and sticky
is one. Nearest-even keeps 5, and rounding away from zero increments
to 6. In the original units those magnitudes are 40 and 48. Both
results are inexact because the remainder is nonzero.

The word decisions of §6.5, Lemmas 6.95–6.97, are represented by
`fixedGuardSticky` and `roundFixed`. The bridge `roundFixed_eq_grid`
decodes the widened index and proves that it and the inexact flag
agree with `roundGrid`.
-/

namespace FormalArithmetic.Float

/-- **Source:** Russinoff, Chapter 6, §6.5, Lemmas 6.95–6.97.
**Definition:** Read guard at the highest discarded position and sticky below it.
**Rationale:** These bits indicate a discarded half and any further fraction.
**Formalization:** The unbounded word magnitude is represented by `Nat`. -/
def fixedGuardSticky (magnitude : Nat) : Nat → Bool × Bool
  | 0 => (false, false)
  | k + 1 => (magnitude.testBit k, decide (magnitude % (2 ^ k) ≠ 0))

/-- **Source:** Russinoff, Chapter 6, §6.5, Lemmas 6.95–6.97.
**Definition:** Return the widened integral grid index and the inexact flag.
**Rationale:** The Boolean increment uses only sign, retained parity, guard and sticky.
**Formalization:** The result retains a carry even if the target word would overflow. -/
def roundFixed (mode : RoundingMode) (negative : Bool) (magnitude dropped : Nat) : Nat × Bool :=
  let kept := magnitude >>> dropped
  let (guard, sticky) := fixedGuardSticky magnitude dropped
  (kept + (roundIncrement mode negative (kept.testBit 0) guard sticky).toNat, guard || sticky)

private theorem scaledHalf (base : Nat) :
    (1 / 2 : Rat) * ((base * 2 : Nat) : Rat) = (base : Rat) := by
  rw [Rat.natCast_mul, Rat.mul_comm (base : Rat), ← Rat.mul_assoc]
  change (1 / 2 : Rat) * 2 * (base : Rat) = (base : Rat)
  rw [Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0), Rat.one_mul]

private theorem frac_half_le (base remainder : Nat) (basePos : 0 < base) :
    (1 / 2 : Rat) ≤ (remainder : Rat) / ((base * 2 : Nat) : Rat) ↔ base ≤ remainder := by
  have hp : 0 < ((base * 2 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have hn := Rat.ne_of_gt hp
  constructor
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp)
    rw [scaledHalf, Rat.div_mul_cancel hn] at hm
    exact Rat.natCast_le_natCast.mp hm
  · intro h
    apply Rat.le_of_mul_le_mul_right (c := ((base * 2 : Nat) : Rat)) _ hp
    rw [scaledHalf, Rat.div_mul_cancel hn]
    exact Rat.natCast_le_natCast.mpr h

private theorem frac_half_eq (base remainder : Nat) (basePos : 0 < base) :
    (remainder : Rat) / ((base * 2 : Nat) : Rat) = (1 / 2 : Rat) ↔ remainder = base := by
  have hp : 0 < ((base * 2 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have hn := Rat.ne_of_gt hp
  constructor
  · intro h
    have hm := congrArg (fun x : Rat => x * ((base * 2 : Nat) : Rat)) h
    rw [Rat.div_mul_cancel hn, scaledHalf] at hm
    exact Rat.natCast_inj.mp hm
  · intro h
    subst remainder
    conv => lhs; lhs; rw [← scaledHalf base]
    exact Rat.mul_div_cancel hn

private theorem frac_zero (base remainder : Nat) (basePos : 0 < base) :
    (remainder : Rat) / ((base * 2 : Nat) : Rat) = 0 ↔ remainder = 0 := by
  have hp : 0 < ((base * 2 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have hn := Rat.ne_of_gt hp
  constructor
  · intro h
    have hm := congrArg (fun x : Rat => x * ((base * 2 : Nat) : Rat)) h
    rw [Rat.div_mul_cancel hn, Rat.zero_mul] at hm
    exact Rat.natCast_eq_zero_iff.mp hm
  · rintro rfl
    simp [Rat.div_def, Rat.zero_mul]

/-- **Source:** Russinoff, Chapter 6, §6.5, Lemmas 6.95–6.97.
**Statement:** The bit extraction produces the same guard and sticky as the
exact rational remainder fraction for any shift distance.
**Proof:** The discarded integer has its guard at weight half the divisor.
The remainder below that bit is zero precisely when the sticky bit is clear.
**Formalization:** No upper bound on the magnitude and no concrete width are needed. -/
theorem fixedGuardSticky_exact (magnitude dropped : Nat) :
    fixedGuardSticky magnitude dropped =
      guardSticky ((magnitude % 2 ^ dropped : Nat) / ((2 ^ dropped : Nat) : Rat)) := by
  cases dropped with
  | zero =>
    have hn : ¬ (1 / 2 : Rat) ≤ 0 := Rat.not_le.mpr (by
      rw [Rat.div_def]
      exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr (by decide)))
    rw [fixedGuardSticky, Nat.pow_zero, Nat.mod_one]
    change (false, false) = guardSticky (0 / 1)
    rw [show (0 / 1 : Rat) = 0 by simp [Rat.div_def, Rat.zero_mul]]
    simp [guardSticky, hn]
  | succ k =>
    let base : Nat := 2 ^ k
    have basePos : 0 < base := Nat.two_pow_pos k
    have hlt : magnitude % base < base := Nat.mod_lt _ basePos
    change (magnitude.testBit k, decide (magnitude % base ≠ 0)) =
      guardSticky ((magnitude % 2 ^ (k + 1) : Nat) / ((2 ^ (k + 1) : Nat) : Rat))
    rw [Nat.pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    change (decide (magnitude / base % 2 = 1), decide (magnitude % base ≠ 0)) =
      guardSticky ((magnitude % (base * 2) : Nat) / ((base * 2 : Nat) : Rat))
    rcases Nat.mod_two_eq_zero_or_one (magnitude / base) with h | h
    · have hd : ¬ base ≤ magnitude % base := by omega
      simp only [guardSticky, frac_half_le base _ basePos, Nat.mod_mul, h, Nat.mul_zero,
        Nat.add_zero, hd, decide_false, Bool.false_eq_true, ite_false]
      simp only [Nat.zero_ne_one, decide_false, ne_eq, frac_zero base _ basePos]
    · have hd : base ≤ magnitude % base + base := by omega
      simp only [guardSticky, frac_half_le base _ basePos, Nat.mod_mul, h, Nat.mul_one, hd,
        decide_true, ite_true]
      have hzero : magnitude % base + base = base ↔ magnitude % base = 0 := by omega
      simp only [ne_eq, frac_half_eq base _ basePos, hzero]

private theorem scaled_floor (magnitude divisor : Nat) (positive : 0 < divisor) :
    ((magnitude : Rat) / (divisor : Rat)).floor = ((magnitude / divisor : Nat) : Int) := by
  have hp : 0 < (divisor : Rat) := Rat.natCast_pos.mpr positive
  apply Int.le_antisymm
  · have h : magnitude < (magnitude / divisor + 1) * divisor :=
      (Nat.div_lt_iff_lt_mul positive).mp (by omega)
    have hr : (magnitude : Rat) < (((magnitude / divisor + 1) * divisor : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr h
    rw [Rat.natCast_mul] at hr
    have hf := Rat.floor_lt_iff.mpr ((Rat.div_lt_iff hp).mpr hr)
    omega
  · apply Rat.le_floor_iff.mpr
    change ((magnitude / divisor : Nat) : Rat) ≤ (magnitude : Rat) / (divisor : Rat)
    have hr : (((magnitude / divisor) * divisor : Nat) : Rat) ≤ (magnitude : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self _ _)
    rw [Rat.natCast_mul] at hr
    apply Rat.le_of_mul_le_mul_right (c := (divisor : Rat)) _ hp
    simpa [Rat.div_mul_cancel (Rat.ne_of_gt hp)] using hr

private theorem scaled_tail (magnitude divisor : Nat) (positive : 0 < divisor) :
    (magnitude : Rat) / (divisor : Rat) - ((magnitude / divisor : Nat) : Rat) =
      (magnitude % divisor : Nat) / (divisor : Rat) := by
  have hp : 0 < (divisor : Rat) := Rat.natCast_pos.mpr positive
  have hn := Rat.ne_of_gt hp
  have hdiv : (divisor * (magnitude / divisor) + magnitude % divisor) = magnitude :=
    Nat.div_add_mod _ _
  have heq := congrArg (fun x : Nat => (x : Rat)) hdiv
  simp only [Rat.natCast_add, Rat.natCast_mul] at heq
  apply Rat.le_antisymm
  all_goals apply Rat.le_of_mul_le_mul_right (c := (divisor : Rat)) _ hp
  all_goals rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.div_mul_cancel hn, Rat.div_mul_cancel hn] <;> grind [Rat.mul_comm]

/-- **Source:** Russinoff, Chapter 6, §6.5, Lemmas 6.95–6.97.
**Statement:** The widened fixed-point result agrees with exact rounding on the
grid of spacing $2^k$, including the inexact flag and the sign.
**Proof:** Dividing by $2^k$ selects the retained prefix and exposes the discarded
bits as the exact remainder fraction. Apply `fixedGuardSticky_exact`.
**Formalization:** A negative sign denotes a strictly positive magnitude. -/
theorem roundFixed_eq_grid (mode : RoundingMode) (negative : Bool) (magnitude dropped : Nat)
    (canonical : negative = true → magnitude ≠ 0) :
    let step : Rat := ((2 ^ dropped : Nat) : Rat)
    let input : Rat := if negative then -(magnitude : Rat) else magnitude
    let result := roundFixed mode negative magnitude dropped
    roundGrid mode step input =
      ⟨if negative then -((result.1 : Rat) * step) else (result.1 : Rat) * step, result.2⟩ := by
  let divisor : Nat := 2 ^ dropped
  have positive : 0 < divisor := Nat.two_pow_pos dropped
  let input : Rat := if negative then -(magnitude : Rat) else magnitude
  have hs : decide (input < 0) = negative := by
    cases negative
    · exact decide_eq_false (Rat.not_lt.mpr (Rat.natCast_nonneg))
    · exact decide_eq_true (Rat.neg_lt_iff.mpr (by
        rw [Rat.neg_zero]
        exact Rat.natCast_pos.mpr (Nat.pos_of_ne_zero (canonical rfl))))
  have hm : (if negative then -input else input) = (magnitude : Rat) := by
    cases negative <;> simp [input, Rat.neg_neg]
  have hbits : guardSticky ((magnitude % divisor : Nat) / (divisor : Rat)) =
      fixedGuardSticky magnitude dropped := (fixedGuardSticky_exact magnitude dropped).symm
  have hparity : (↑(magnitude / divisor) : Int) % 2 = 1 ↔ magnitude / divisor % 2 = 1 :=
    Int.natCast_inj
  change roundGrid mode (divisor : Rat) input = _
  simp only [roundGrid, hs, hm, scaled_floor magnitude divisor positive, Rat.intCast_natCast,
    scaled_tail magnitude divisor positive, hbits, hparity, roundFixed,
    Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one,
    ← Int.natCast_add]
  rfl

end FormalArithmetic.Float
