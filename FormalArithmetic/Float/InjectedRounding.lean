import FormalArithmetic.Float.WordRounding

/-!
# Rounding by injecting a constant

If an adder already forms the value to be rounded, its carry can make
the rounding decision too. Adding a small bias in the part of the word
that will be shifted away produces a carry exactly when the retained
part should increase. For a grid of width $2h$,
the directed modes inject either zero or $2h-1$. The latter advances
the result when any discarded bit is set. Nearest-away injects $h$.

For nearest-even, the bias is $h$ when the retained integer is odd and
$h-1$ when it is even. This implements the midpoint adjustment by
choosing one of two constants before the addition. The discarded bits
of the injected word also determine exactness. Since the constant is
smaller than the grid step, this residue equals the injected constant
precisely when the original word was on the grid.

## Letting the adder produce the increment

If the shift divisor is $D=2h$ and the discarded part is $t$,
adding a bias $C$ to the low slice produces a carry precisely
when $t+C\ge D$. Thus $C=h$ detects the half-step for nearest-away,
and $C=D-1$ detects any nonzero tail for outward rounding. With
an even retained index, moving the threshold from $h$ to $h+1$
keeps the current index at a nearest-even tie.

`roundFixedInjected` models this version with access to the
original retained parity. `roundFixedInjected_eq_roundFixed`
checks it against the guard-and-sticky algorithm from Lemma 6.95.
The equality also covers the residue test for the inexact flag
from Corollary 6.96.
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

/-!
The variant above selects the nearest-even bias using the original retained bit.
When an adder already produces a sum with a fixed nearest bias, that original
bit need not be available. The injected remainder is zero precisely at a
midpoint. At that midpoint, clearing the low bit of the injected quotient
selects the even endpoint.

For a four-unit grid under nearest-even, 10 and 14 are
midpoints and the fixed bias is 2. The injected sums 12 and 16
leave zero residue and give shifted quotients 3 and 4.
`roundFromInjected` clears the low bit at each midpoint and
returns 2 and 4. An input on the grid, such as 12, leaves
residue 2 after injection and reports an exact result.

`bookInjectionBias` and `roundFromInjected_correct` specify
this fixed-bias path of Corollary 6.96 and Lemma 6.110.
The later tininess detector can share this injected word.
-/

/-- **Source:** Russinoff, Chapter 6, §6.5, Corollary 6.96 and §6.7, Lemma 6.110.
**Definition:** Inject the book's mode-dependent constant, independent of the
original quotient parity.
**Rationale:** Nearest rounding always adds half a grid step.
**Formalization:** The $k+1$ discarded bits have divisor $2^{k+1}$. -/
def bookInjectionBias (mode : RoundingMode) (negative : Bool) (k : Nat) : Nat :=
  injectionBias mode negative true (2 ^ k)

/-- **Source:** Russinoff, Chapter 6, Corollary 6.96 and Lemma 6.110.
**Definition:** Recover the rounded quotient and exactness from an injected word.
**Rationale:** Only a nearest-even midpoint needs a quotient correction.
**Formalization:** The input is already the sum of the magnitude and the book's
bias. The operation keeps an unbounded quotient to preserve carry. -/
def roundFromInjected (mode : RoundingMode) (negative : Bool) (k injected : Nat) : Nat × Bool :=
  let quotient := injected >>> (k + 1)
  let tail := injected % 2 ^ (k + 1)
  let rounded := if mode = .nearestEven ∧ tail = 0 then quotient - quotient % 2 else quotient
  (rounded, decide (tail ≠ bookInjectionBias mode negative k))

private theorem split_shifted_residue (magnitude half : Nat) (positive : 0 < half) :
    (magnitude + half) % (half * 2) = 0 ↔ magnitude % (half * 2) = half := by
  have hbound := Nat.mod_lt magnitude (by omega : 0 < half * 2)
  rw [← Nat.mod_add_mod magnitude (half * 2) half]
  by_cases h : magnitude % (half * 2) + half < half * 2
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem nearestEvenFromInjected (negative : Bool) (magnitude k : Nat) :
    roundFromInjected .nearestEven negative k
      (magnitude + bookInjectionBias .nearestEven negative k) =
      roundFixed .nearestEven negative magnitude (k + 1) := by
  let half : Nat := 2 ^ k
  let divisor : Nat := half * 2
  let quotient := magnitude / divisor
  let remainder := magnitude % divisor
  let guard := magnitude.testBit k
  let low := magnitude % half
  have hp : 0 < half := Nat.two_pow_pos k
  have hd : 0 < divisor := by dsimp [divisor]; omega
  have hlow : low < half := Nat.mod_lt magnitude hp
  have hrem : remainder = low + half * guard.toNat := by
    change magnitude % (half * 2) = low + half * (magnitude.testBit k).toNat
    rw [Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
    change low + half * (magnitude / half % 2) =
      low + half * (decide (magnitude / half % 2 = 1)).toNat
    rcases Nat.mod_two_eq_zero_or_one (magnitude / half) with h | h <;> simp [h]
  have qShifted : (magnitude + half) / divisor =
      quotient + (decide (divisor ≤ remainder + half)).toNat := by
    rw [injected_div magnitude half divisor hd]
    change quotient + (remainder + half) / divisor = _
    have hlt : remainder < divisor := Nat.mod_lt magnitude hd
    have hne : remainder + half < 2 * divisor := by dsimp [divisor] at *; omega
    rw [div_eq_decision hne]
  have tailZero : (magnitude + half) % divisor = 0 ↔ remainder = half :=
    split_shifted_residue magnitude half hp
  have hodd (n : Nat) : n + 1 - (n + 1) % 2 = n + (n.testBit 0).toNat := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [Nat.pow_zero, Nat.div_one]
    rw [Nat.add_mod n 1 2]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega
  have hflag : decide ((magnitude + half) % divisor ≠ half) =
      (guard || decide (low ≠ 0)) := by
    have hb : half < divisor := by dsimp [divisor]; omega
    simp only [ne_eq, injected_exact magnitude half divisor hb]
    change decide (remainder ≠ 0) = _
    rw [hrem]
    cases hg : guard <;> simp [Nat.ne_of_gt hp]
  simp only [roundFromInjected, bookInjectionBias, injectionBias,
    roundFixed, fixedGuardSticky, Nat.shiftRight_eq_div_pow, Nat.pow_succ, roundIncrement, true_and]
  change ((if (magnitude + half) % divisor = 0 then
      (magnitude + half) / divisor - ((magnitude + half) / divisor) % 2
    else (magnitude + half) / divisor),
      decide ((magnitude + half) % divisor ≠ half)) =
    (quotient + (guard && (decide (low ≠ 0) || quotient.testBit 0)).toNat, guard || decide (low ≠ 0))
  simp only [qShifted, hflag, tailZero]
  have hgt : (divisor ≤ remainder + half) ↔ half ≤ remainder := by dsimp [divisor]; omega
  simp only [hgt]
  cases hg : guard
  · have hl : remainder < half := by rw [hrem]; simp [hg, hlow]
    simp [Nat.ne_of_lt hl, Nat.not_le.mpr hl]
  · have hle : half ≤ remainder := by rw [hrem]; simp [hg]
    have he : remainder = half ↔ low = 0 := by rw [hrem]; simp [hg]
    by_cases hl : low = 0
    · simp [hle, he, hl, hodd]
    · simp [hle, he, hl]

/-- **Source:** Russinoff, Chapter 6, Corollary 6.96 and Lemma 6.110.
**Statement:** The quotient and flag recovered from the fixed-bias injected
word agree with the guard and sticky reference implementation.
**Proof:** The remainder is zero at a nearest-even midpoint, where clearing
the low retained bit selects the even endpoint. Injected residue equals
the injected constant exactly when the original remainder was zero.
**Formalization:** This equality covers the six common modes. Odd rounding
uses its own sticky-bit rule. -/
theorem roundFromInjected_correct (mode : RoundingMode) (negative : Bool)
    (magnitude k : Nat) (common : mode ≠ .toOdd) :
    roundFromInjected mode negative k (magnitude + bookInjectionBias mode negative k) =
      roundFixed mode negative magnitude (k + 1) := by
  by_cases he : mode = .nearestEven
  · subst mode
    exact nearestEvenFromInjected negative magnitude k
  · rw [← roundFixedInjected_eq_roundFixed]
    have hs (odd : Bool) : bookInjectionBias mode negative k =
        injectionBias mode negative odd (2 ^ k) := by
      cases mode <;> cases negative <;> simp [bookInjectionBias, injectionBias] at he ⊢
    have hdiv : 2 ^ (k + 1) = 2 * 2 ^ k := by simp [Nat.pow_succ, Nat.mul_comm]
    simp only [roundFromInjected, roundFixedInjected, common, ite_false, he, false_and,
      hdiv]
    simp only [hs ((magnitude >>> (k + 1)).testBit 0)]

end FormalArithmetic.Float
