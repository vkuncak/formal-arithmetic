import FormalArithmetic.Float.WordRounding

/-!
# Odd rounding as an intermediate step

A product can be too wide even for the intermediate word that feeds
the final rounder. Rounding it to nearest there can turn a value just
above a final midpoint into an apparent tie. Odd rounding leaves an
exact intermediate alone. On an inexact intermediate it forces the
last retained bit to one, which requires no carry.

When the final rounding discards at least two more bits, the modified bit
will be below the final guard position. It contributes to the final sticky
bit, exactly as the original discarded tail did. The retained word and
guard bit are unchanged. Consequently both rounding paths use the same
decision and report the same inexact flag.

## Carrying evidence of a discarded tail

Suppose a wide product passes through two datapaths. The first
drops two bits and the second drops two more. With $M=81$,
truncating the first stage gives 20 with discarded remainder 1.
The odd step gives 21. At the second stage this changes the
discarded slice from `00` to `01`. Both paths have retained index
5 and guard zero. The odd path reports the inexact tail, as does
direct rounding of 81 with a four-bit shift.

The second stage needs at least two bits below its retained word
so the odd marker lands below its guard. This is the word version
of §6.5, Lemma 6.92. `roundFixed_odd_intermediate` proves equality
of the complete `roundFixed` result, including the inexact flag,
for any first shift and at least two further dropped bits.
-/

namespace FormalArithmetic.Float

private theorem or_one_eq_increment (n : Nat) :
    n ||| 1 = n + (!n.testBit 0).toNat := by
  have hlo : (n ||| 1) % 2 = 1 := Nat.or_mod_two_eq_one.mpr (Or.inr rfl)
  have hhi : (n ||| 1) / 2 = n / 2 := by simp [Nat.or_div_two]
  have ha := Nat.mod_add_div n 2
  have hb := Nat.mod_add_div (n ||| 1) 2
  rw [hlo, hhi] at hb
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

private theorem roundOdd_sets_sticky (negative : Bool) (magnitude dropped : Nat) :
    (roundFixed .toOdd negative magnitude dropped).1 =
      (magnitude >>> dropped) ||| (roundFixed .toOdd negative magnitude dropped).2.toNat := by
  simp only [roundFixed, roundIncrement]
  cases (fixedGuardSticky magnitude dropped).1 || (fixedGuardSticky magnitude dropped).2
  · simp
  · simpa using (or_one_eq_increment (magnitude >>> dropped)).symm

private theorem tail_split (magnitude lower upper : Nat) :
    (decide ((magnitude >>> lower) % 2 ^ upper ≠ 0) || decide (magnitude % 2 ^ lower ≠ 0)) =
      decide (magnitude % 2 ^ (lower + upper) ≠ 0) := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mod_mul]
  by_cases h : magnitude % 2 ^ lower = 0
  · simp [h, Nat.mul_eq_zero]
  · simp [h]

private theorem fixedInexact (magnitude dropped : Nat) :
    ((fixedGuardSticky magnitude dropped).1 || (fixedGuardSticky magnitude dropped).2) =
      decide (magnitude % 2 ^ dropped ≠ 0) := by
  cases dropped with
  | zero => simp [fixedGuardSticky, Nat.mod_one]
  | succ k =>
    have hmod : magnitude / 2 ^ k % 2 ≠ 0 ↔ magnitude / 2 ^ k % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (magnitude / 2 ^ k) with h | h <;> simp [h]
    simpa only [fixedGuardSticky, Nat.testBit_eq_decide_div_mod_eq,
      Nat.shiftRight_eq_div_pow, hmod] using tail_split magnitude k 1

private theorem sticky_lt_two_pow (sticky : Bool) (k : Nat) :
    sticky.toNat < 2 ^ (k + 1) := by
  cases sticky
  · exact Nat.two_pow_pos _
  · exact Nat.one_lt_two_pow (by omega)

private theorem jam_shift (n : Nat) (sticky : Bool) (k : Nat) :
    (n ||| sticky.toNat) >>> (k + 1) = n >>> (k + 1) := by
  rw [Nat.shiftRight_or_distrib, Nat.shiftRight_eq_div_pow sticky.toNat]
  rw [Nat.div_eq_of_lt (sticky_lt_two_pow sticky k), Nat.or_zero]

private theorem jam_guard (n : Nat) (sticky : Bool) (k : Nat) :
    (n ||| sticky.toNat).testBit (k + 1) = n.testBit (k + 1) := by
  rw [Nat.testBit_or, Nat.testBit_lt_two_pow (sticky_lt_two_pow sticky k), Bool.or_false]

private theorem jam_sticky (n : Nat) (sticky : Bool) (k : Nat) :
    decide ((n ||| sticky.toNat) % 2 ^ (k + 1) ≠ 0) =
      (decide (n % 2 ^ (k + 1) ≠ 0) || sticky) := by
  rw [Nat.or_mod_two_pow, Nat.mod_eq_of_lt (sticky_lt_two_pow sticky k)]
  cases sticky <;> simp

/-- **Source:** Russinoff, Chapter 6, §6.5, Lemma 6.92.
**Statement:** For fixed-point inputs, odd rounding before a final rounding
that discards at least two additional bits gives the direct result and its flag.
**Proof:** Setting the intermediate low bit has no effect on the final retained
word or guard. The final sticky bit sees exactly the bits discarded in either step.
**Formalization:** The fixed grid permits arbitrary nonnegative shift distances.
The two extra bits appear as an additive parameter in the final distance. -/
theorem roundFixed_odd_intermediate (mode : RoundingMode) (negative : Bool)
    (magnitude first extra : Nat) :
    roundFixed mode negative (roundFixed .toOdd negative magnitude first).1 (extra + 2) =
      roundFixed mode negative magnitude (first + (extra + 2)) := by
  have htwo : first + (extra + 2) = (first + (extra + 1)) + 1 := by omega
  have hfirst : (roundFixed .toOdd negative magnitude first).2 =
      decide (magnitude % 2 ^ first ≠ 0) := fixedInexact magnitude first
  rw [roundOdd_sets_sticky, hfirst]
  unfold roundFixed
  simp only [htwo, fixedGuardSticky, jam_guard, jam_sticky, jam_shift, Nat.testBit_shiftRight,
    tail_split, ← Nat.shiftRight_add]
  rfl

end FormalArithmetic.Float
