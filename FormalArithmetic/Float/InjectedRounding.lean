import FormalArithmetic.Float.WordRounding

/-!
# Rounding by injecting a constant

A right shift ordinarily truncates. Adding a constant before shifting
lets the adder do the increment as well. For a grid of width $2h$,
the directed modes inject either zero or $2h-1$. The latter advances
the result when any discarded bit is set. Nearest-away injects $h$.

For nearest-even, the bias is $h$ when the retained integer is odd and
$h-1$ when it is even. This implements the midpoint adjustment by
choosing one of two constants before the addition. The discarded bits
of the injected word also determine exactness. Since the constant is
smaller than the grid step, this residue equals the injected constant
precisely when the original word was on the grid.
-/

namespace FormalArithmetic.Float

private def injectionBias (mode : RoundingMode) (negative odd : Bool) (half : Nat) : Nat :=
  match mode with
  | .towardZero | .toOdd => 0
  | .awayFromZero => 2 * half - 1
  | .towardPositive => if negative then 0 else 2 * half - 1
  | .towardNegative => if negative then 2 * half - 1 else 0
  | .nearestAway => half
  | .nearestEven => if odd then half else half - 1

/-- **Source:** Russinoff, Chapter 6, §6.5, Lemma 6.95 and Corollary 6.96.
**Definition:** Round a magnitude by injecting a rounding constant and shifting.
Read inexactness by comparing the injected word's discarded residue to the constant.
**Rationale:** The bias carries into the retained prefix precisely when it must increment.
**Formalization:** The nearest-even midpoint adjustment is folded into the bias.
Odd rounding uses its bit rule and a zero shift returns the unchanged word. -/
def roundFixedInjected (mode : RoundingMode) (negative : Bool) (magnitude dropped : Nat) : Nat × Bool :=
  if mode = .toOdd then roundFixed mode negative magnitude dropped else
  match dropped with
  | 0 => (magnitude, false)
  | k + 1 =>
    let half := 2 ^ k
    let step := 2 * half
    let bias := injectionBias mode negative ((magnitude >>> (k + 1)).testBit 0) half
    let injected := magnitude + bias
    (injected >>> (k + 1), decide (injected % step ≠ bias))

private theorem bias_lt (mode : RoundingMode) (negative odd : Bool) {half : Nat}
    (positive : 0 < half) :
    injectionBias mode negative odd half < 2 * half := by
  cases mode <;> cases negative <;> cases odd <;> simp [injectionBias] <;> omega

private theorem div_eq_decision {a base : Nat} (bound : a < 2 * base) :
    a / base = (decide (base ≤ a)).toNat := by
  by_cases h : base ≤ a
  · simp only [h, decide_true, Bool.toNat_true]
    apply Nat.div_eq_of_lt_le <;> omega
  · simp only [h, decide_false, Bool.toNat_false]
    exact Nat.div_eq_of_lt (by omega)

private theorem bias_increment (mode : RoundingMode) (negative odd guard : Bool) {tail half : Nat}
    (inRange : tail < half) (common : mode ≠ .toOdd) :
    (tail + half * guard.toNat + injectionBias mode negative odd half) / (2 * half) =
      (roundIncrement mode negative odd guard (decide (tail ≠ 0))).toNat := by
  have hp : 0 < half := by omega
  have hbound : tail + half * guard.toNat + injectionBias mode negative odd half < 2 * (2 * half) := by
    have hb := bias_lt mode negative odd hp
    cases guard <;> simp at * <;> omega
  rw [div_eq_decision hbound]
  clear hbound
  cases mode <;> cases negative <;> cases odd <;> cases guard <;>
    by_cases cleared : tail = 0 <;>
    simp [injectionBias, roundIncrement, cleared] at common ⊢
  all_goals first | (apply decide_eq_false; omega) | (apply decide_eq_true; omega) | omega

private theorem injected_div (magnitude bias divisor : Nat) (positive : 0 < divisor) :
    (magnitude + bias) / divisor = magnitude / divisor + (magnitude % divisor + bias) / divisor := by
  conv => lhs; lhs; lhs; rw [← Nat.div_add_mod magnitude divisor]
  rw [Nat.add_assoc, Nat.mul_add_div positive]

private theorem injected_exact (magnitude bias divisor : Nat) (bounded : bias < divisor) :
    (magnitude + bias) % divisor = bias ↔ magnitude % divisor = 0 := by
  have htail := Nat.mod_lt magnitude (by omega : 0 < divisor)
  rw [← Nat.mod_add_mod magnitude divisor bias]
  by_cases h : magnitude % divisor + bias < divisor
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- **Source:** Russinoff, Chapter 6, §6.5, Lemma 6.95 and Corollary 6.96.
**Statement:** Constant-injection rounding returns the same value and inexact flag
as the guard and sticky bit algorithm.
**Proof:** Only the carry from the remainder changes the retained index. Its
threshold agrees with the Boolean increment rule for each constant.
**Formalization:** Width, sign, and shift distance are all parameters. -/
theorem roundFixedInjected_eq_roundFixed (mode : RoundingMode) (negative : Bool)
    (magnitude dropped : Nat) :
    roundFixedInjected mode negative magnitude dropped =
      roundFixed mode negative magnitude dropped := by
  by_cases common : mode = .toOdd
  · simp [roundFixedInjected, common]
  cases dropped with
  | zero =>
    simp only [roundFixedInjected, common, ite_false, roundFixed, fixedGuardSticky,
      Nat.shiftRight_zero]
    cases mode <;> cases negative <;> simp [roundIncrement]
  | succ k =>
    let half : Nat := 2 ^ k
    have hp : 0 < half := Nat.two_pow_pos k
    let odd := (magnitude >>> (k + 1)).testBit 0
    let guard := magnitude.testBit k
    let low := magnitude % half
    let bias := injectionBias mode negative odd half
    have hb : bias < 2 * half := bias_lt mode negative odd hp
    have hlow : low < half := Nat.mod_lt _ hp
    have step : 2 ^ (k + 1) = 2 * half := by simp [Nat.pow_succ, half, Nat.mul_comm]
    have rem : magnitude % (2 * half) = low + half * guard.toNat := by
      change magnitude % (2 * half) = low + half * (magnitude.testBit k).toNat
      rw [Nat.mul_comm 2 half, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
      change low + half * (magnitude / half % 2) =
        low + half * (decide (magnitude / half % 2 = 1)).toNat
      rcases Nat.mod_two_eq_zero_or_one (magnitude / half) with h | h <;> simp [h]
    have hflag : decide (magnitude % (2 * half) ≠ 0) =
        (guard || decide (low ≠ 0)) := by
      rw [rem]
      cases guard <;> simp [Nat.ne_of_gt hp]
    simp only [roundFixedInjected, common, ite_false, roundFixed, fixedGuardSticky]
    change ((magnitude + bias) >>> (k + 1), decide ((magnitude + bias) % (2 * half) ≠ bias)) =
      (magnitude >>> (k + 1) + (roundIncrement mode negative odd guard (decide (low ≠ 0))).toNat,
        guard || decide (low ≠ 0))
    rw [Nat.shiftRight_eq_div_pow (magnitude + bias), Nat.shiftRight_eq_div_pow magnitude, step,
      injected_div _ _ _ (by omega)]
    have hvalue := bias_increment mode negative odd guard hlow common
    change (low + half * guard.toNat + bias) / (2 * half) = _ at hvalue
    simp only [rem, hvalue, ne_eq, injected_exact _ _ _ hb]
    rw [rem] at hflag
    exact congrArg (fun f => (_, f)) hflag

end FormalArithmetic.Float
