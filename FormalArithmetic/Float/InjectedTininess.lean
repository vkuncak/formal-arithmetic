import FormalArithmetic.Float.TininessThreshold
import FormalArithmetic.Float.InjectedRounding

/-!
# Tininess from an injected sum

Can the underflow detector share the rounder's adder? At its output
the word already contains $M+C$, where $M$ is the unrounded magnitude
and $C$ is the rounding bias. A comparison with a threshold $B$ on $M$ can use the
same comparison with $B+C$ on the injected word.

For before-rounding tininess, $B$ is the normal boundary in word units.
For after-rounding tininess, use the precision grid of the binade below
that boundary. Rounding toward the boundary allows equality one fine
step below it. Nearest rounding requires a strict comparison one
half of a fine step below it. These displacements are powers of two
when the denormal round drops at least two bits.

## One sum feeds the rounder and the detector

Take word units of $1/128$, precision four, a smallest normal
of $1/4$, and nearest-even. The normal boundary in word units
is 32. The denormal shift discards two bits, so it has a
four-unit grid step and a bias of 2. With input magnitude 31
the injected sum is 33 and the translated boundary is 34.
The before-rounding test reads $33<34$ and returns true.
The after-rounding test reads $33+1<34$ and returns false.
The extra unit is half the two-unit step of unrestricted
precision near the boundary. At equality, nearest-even
reaches the smallest normal.

The same injected word goes to `roundFromInjected` to recover
the rounded denormal index and the inexact flag. This is the
connection in Corollary 6.96 and Lemma 6.110.
`tinyFromInjected_binary_correct` checks the integer comparisons
against `isTiny`, with word unit and boundary determined by
the selected binary format parameters.

```lean
import FormalArithmetic.Float.InjectedTininess
open FormalArithmetic.Float

#eval tinyFromInjected .beforeRounding .nearestEven false 0 32 33
#eval tinyFromInjected .afterRounding .nearestEven false 0 32 33
```
-/

namespace FormalArithmetic.Float

private def increasesMagnitude (mode : RoundingMode) (negative : Bool) : Bool :=
  match mode with
  | .awayFromZero => true
  | .towardPositive => !negative
  | .towardNegative => negative
  | _ => false

private def isNearest (mode : RoundingMode) : Bool :=
  match mode with
  | .nearestEven | .nearestAway => true
  | _ => false

/-- **Source:** Russinoff, Chapter 6, §6.7, Lemma 6.110.
**Definition:** The constant added to the integer magnitude when preparing
denormal rounding. The denormal shift drops `extra + 2` bits.
**Rationale:** Outward rounding uses a bias of one step minus one, and nearest
rounding uses half a denormal step.
**Formalization:** The detector receives the injected word and the selected mode. -/
def tininessInjectionBias (mode : RoundingMode) (negative : Bool) (extra : Nat) : Nat :=
  bookInjectionBias mode negative (extra + 1)

/-- **Source:** Russinoff, Chapter 6, §6.7, Lemma 6.110.
**Definition:** Compare an injected sum with the normal boundary and the
appropriate rounding displacement.
**Rationale:** Translating both sides by the injection bias preserves the
comparison. The outward and nearest comparisons differ at equality.
**Formalization:** This form compares integers directly, with no need to
recover the original magnitude or calculate its exponent. -/
def tinyFromInjected (timing : TininessMode) (mode : RoundingMode) (negative : Bool)
    (extra boundary injected : Nat) : Bool :=
  let target := boundary + tininessInjectionBias mode negative extra
  match timing with
  | .beforeRounding => decide (injected < target)
  | .afterRounding =>
    if isNearest mode then decide (injected + 2 ^ extra < target)
    else if increasesMagnitude mode negative then decide (injected + 2 ^ (extra + 1) ≤ target)
    else decide (injected < target)

private theorem half_step (unit : Rat) (extra : Nat) :
    (1 / 2 : Rat) * (((2 ^ (extra + 1) : Nat) : Rat) * unit) =
      ((2 ^ extra : Nat) : Rat) * unit := by
  rw [Nat.pow_succ, Rat.natCast_mul, Rat.mul_comm ((2 ^ extra : Nat) : Rat), ← Rat.mul_assoc,
    ← Rat.mul_assoc]
  change ((1 / 2 : Rat) * 2) * ((2 ^ extra : Nat) : Rat) * unit = _
  rw [Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0), Rat.one_mul]

private theorem sum_steps (unit : Rat) (extra : Nat) :
    ((2 ^ extra : Nat) : Rat) * unit + ((2 ^ extra : Nat) : Rat) * unit =
      ((2 ^ (extra + 1) : Nat) : Rat) * unit := by
  rw [← Rat.add_mul, ← Rat.natCast_add, Nat.pow_succ, Nat.mul_two]

private theorem mul_le_iff {a b c : Rat} (positive : 0 < c) :
    a * c ≤ b * c ↔ a ≤ b :=
  ⟨fun h => Rat.le_of_mul_le_mul_right h positive,
    fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt positive)⟩

private theorem scale_le_iff (unit : Rat) (left right : Nat) (positive : 0 < unit) :
    (left : Rat) * unit ≤ (right : Rat) * unit ↔ left ≤ right := by
  rw [mul_le_iff positive, Rat.natCast_le_natCast]

private theorem scale_lt_iff (unit : Rat) (left right : Nat) (positive : 0 < unit) :
    (left : Rat) * unit < (right : Rat) * unit ↔ left < right := by
  rw [Rat.mul_lt_mul_right positive, Rat.natCast_lt_natCast]

/-- **Source:** Russinoff, Chapter 6, §6.7, Lemma 6.110.
**Statement:** An injected sum gives the same before- and after-rounding
tininess decisions as the rational specification, including at and above the boundary.
**Proof:** The two displacement thresholds coincide with the preceding grid
point and midpoint of the unrestricted-precision grid. Shift both comparisons
by the common bias.
**Formalization:** The representation hypotheses identify the normal boundary
and the fine grid step in units of the input word. The precision is positive
and a negative sign denotes a nonzero magnitude. -/
theorem tinyFromInjected_correct (timing : TininessMode) (mode : RoundingMode) (negative : Bool)
    (extra boundary magnitude precision : Nat) (minNormalExponent : Int)
    (unit : Rat) (positive : 0 < unit) (valid : 0 < precision)
    (canonical : negative = true → magnitude ≠ 0)
    (hboundary : (boundary : Rat) * unit = binaryScale minNormalExponent)
    (hstep : ((2 ^ (extra + 1) : Nat) : Rat) * unit =
      binaryScale (minNormalExponent - (precision : Int))) :
    let sum := magnitude + tininessInjectionBias mode negative extra
    let decoded := (magnitude : Rat) * unit
    let input := if negative then -decoded else decoded
    tinyFromInjected timing mode negative extra boundary sum =
      isTiny timing mode precision minNormalExponent input := by
  let decoded := (magnitude : Rat) * unit
  let input := if negative then -decoded else decoded
  let step := binaryScale (minNormalExponent - (precision : Int))
  change ((2 ^ (extra + 1) : Nat) : Rat) * unit = step at hstep
  let scaled := input.abs / step
  let target : Int := ↑(2 ^ precision : Nat)
  let previous : Rat := ((target - 1 : Int) : Rat)
  have stepPos : 0 < step := binaryScale_pos _
  have decodedNonneg : 0 ≤ decoded := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt positive)
  have sign : decide (input < 0) = negative := by
    cases hn : negative
    · have hs : ¬decoded < 0 := Rat.not_lt.mpr decodedNonneg
      simp [input, hn, hs]
    · have hp : 0 < decoded :=
        Rat.mul_pos (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero (canonical hn))) positive
      have hs : -decoded < 0 := Rat.neg_lt_iff.mpr (by simpa [Rat.neg_zero] using hp)
      simp [input, hn, hs]
  have habs : input.abs = decoded := by
    cases hn : negative <;> simp [input, hn, Rat.abs_neg, Rat.abs_of_nonneg decodedNonneg]
  let sum := magnitude + tininessInjectionBias mode negative extra
  change tinyFromInjected timing mode negative extra boundary sum =
    isTiny timing mode precision minNormalExponent input
  cases timing
  case beforeRounding =>
    have he : input.abs < binaryScale minNormalExponent ↔ magnitude < boundary := by
      rw [habs, ← hboundary]
      exact scale_lt_iff unit magnitude boundary positive
    simp [tinyFromInjected, sum, isTiny, he]
  case afterRounding =>
    by_cases below : magnitude < boundary
    · have hbelow : input.abs < binaryScale minNormalExponent := by
        rw [habs, ← hboundary]
        exact (scale_lt_iff unit magnitude boundary positive).mpr below
      rw [afterRoundingTiny_threshold_all mode input minNormalExponent precision valid hbelow, sign]
      change tinyFromInjected .afterRounding mode negative extra boundary sum =
        tinyBelowGridBoundary mode negative target scaled
      have hb : (target : Rat) * step = binaryScale minNormalExponent := by
        change ((2 ^ precision : Nat) : Rat) * binaryScale (minNormalExponent - (precision : Int)) =
          binaryScale minNormalExponent
        rw [show ((2 ^ precision : Nat) : Rat) = binaryScale (precision : Int) by
          simp [binaryScale, Rat.zpow_natCast]]
        rw [← binaryScale_add]
        congr 1
        omega
      have hprev : previous * step + step = binaryScale minNormalExponent := by
        dsimp only [previous]
        rw [Rat.intCast_sub, Rat.intCast_one, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.one_mul,
          Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
        exact hb
      have hmid : (previous + 1 / 2) * step + ((2 ^ extra : Nat) : Rat) * unit =
          binaryScale minNormalExponent := by
        rw [Rat.add_mul, Rat.add_assoc]
        have he : (1 / 2 : Rat) * step = ((2 ^ extra : Nat) : Rat) * unit := by
          rw [← hstep]
          exact half_step unit extra
        rw [he, sum_steps, hstep]
        exact hprev
      have outward : scaled ≤ previous ↔ magnitude + 2 ^ (extra + 1) ≤ boundary := by
        dsimp only [scaled]
        rw [← mul_le_iff stepPos, Rat.div_mul_cancel (Rat.ne_of_gt stepPos),
          ← Rat.add_le_add_right (c := step), hprev, habs, ← hstep, ← Rat.add_mul, ← Rat.natCast_add,
          ← hboundary, scale_le_iff unit _ _ positive]
      have nearest : scaled < previous + 1 / 2 ↔ magnitude + 2 ^ extra < boundary := by
        dsimp only [scaled]
        rw [Rat.div_lt_iff stepPos, ← Rat.add_lt_add_right (c := ((2 ^ extra : Nat) : Rat) * unit),
          hmid, habs, ← Rat.add_mul, ← Rat.natCast_add, ← hboundary, scale_lt_iff unit _ _ positive]
      change scaled ≤ ((target - 1 : Int) : Rat) ↔ _ at outward
      change scaled < ((target - 1 : Int) : Rat) + 1 / 2 ↔ _ at nearest
      simp only [Rat.intCast_sub, Rat.intCast_one] at outward nearest
      cases mode <;> cases negative <;>
        simp [tinyFromInjected, tinyBelowGridBoundary, isNearest, increasesMagnitude, sum, below,
          tininessInjectionBias, outward, nearest, Nat.add_right_comm]
    · have hge : boundary ≤ magnitude := Nat.le_of_not_gt below
      have hnormal : binaryScale minNormalExponent ≤ input.abs := by
        rw [habs, ← hboundary]
        exact (scale_le_iff unit boundary magnitude positive).mpr hge
      rw [afterRoundingTiny_of_normal mode input minNormalExponent precision valid hnormal]
      have hpow : 0 < 2 ^ extra := Nat.two_pow_pos _
      have hpow' : 0 < 2 ^ (extra + 1) := Nat.two_pow_pos _
      cases mode <;> cases negative <;>
        simp [tinyFromInjected, isNearest, increasesMagnitude, sum, tininessInjectionBias,
          Nat.add_right_comm, below] <;> omega

/-- **Source:** Russinoff, Chapter 6, §6.7, Lemma 6.110.
**Statement:** With $p$ significand bits and at least two discarded bits, the
translated integer comparisons give both tininess flags at the represented
magnitude.
**Proof:** The chosen word unit makes the normal boundary and the fine grid
step powers of two. Use the injected comparison theorem.
**Formalization:** The denormal shift is `extra + 2`. The boundary has word
index $2^{p+\mathrm{extra}+1}$. -/
theorem tinyFromInjected_binary_correct (timing : TininessMode) (mode : RoundingMode)
    (negative : Bool) (extra magnitude precision : Nat) (minNormalExponent : Int)
    (valid : 0 < precision) (canonical : negative = true → magnitude ≠ 0) :
    let shift := precision + (extra + 1)
    let unit := binaryScale (minNormalExponent - (shift : Int))
    let decoded := (magnitude : Rat) * unit
    let input := if negative then -decoded else decoded
    let sum := magnitude + tininessInjectionBias mode negative extra
    tinyFromInjected timing mode negative extra (2 ^ shift) sum =
      isTiny timing mode precision minNormalExponent input := by
  let shift := precision + (extra + 1)
  let unit := binaryScale (minNormalExponent - (shift : Int))
  have hpow (n : Nat) : ((2 ^ n : Nat) : Rat) = binaryScale (n : Int) := by
    simp [binaryScale, Rat.zpow_natCast]
  have hboundary : ((2 ^ shift : Nat) : Rat) * unit = binaryScale minNormalExponent := by
    dsimp only [unit]
    rw [hpow, ← binaryScale_add]
    congr 1
    omega
  have hstep : ((2 ^ (extra + 1) : Nat) : Rat) * unit =
      binaryScale (minNormalExponent - (precision : Int)) := by
    dsimp only [unit]
    rw [hpow, ← binaryScale_add]
    congr 1
    dsimp only [shift]
    omega
  exact tinyFromInjected_correct timing mode negative extra (2 ^ shift) magnitude precision
    minNormalExponent unit (binaryScale_pos _) valid canonical hboundary hstep

end FormalArithmetic.Float
