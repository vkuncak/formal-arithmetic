import FormalArithmetic.Add.OrderedLZA

/-!
# Anticipating cancellation in either order

Equal exponents leave a subtractor with a timing problem. Either
significand might be larger, yet the normalizer needs the size of the
difference. A predictor can examine both cancellation patterns at once.
It compares propagate, generate and kill bits in adjacent columns. A
break in both patterns locates the leading one to within one place
under the conditions below. Complementing both operands exchanges
generate and kill, leaving the prediction unchanged.

For four-bit operands 12 and 6, the low sums are 2 and 3. For their
complements 3 and 9, the complemented low sums are 3 and 2. Both
computations give the same three-bit prediction word.

## Work while the order is unknown

The near path may need a shift before the sign of the difference
is available. For a subtraction, write the two adder inputs as
$a$ and the complement of $b$, both at width $n$. Set $M=2^n$.
With carry-in one the low sum represents $a-b$ modulo $M$.
If the unsigned sum of the two adder inputs is above $M$,
the desired magnitudes come from the low sums. If it is below
$M-2$, they come from the complements of the low sums. These
are the two branches of `unorderedSumPredictor_correct`, with the
high propagate bit set. In the equal-exponent case that bit is set
when both original significands begin with one, because the second
significand has been complemented at the adder input.

In §8.3, Lemma 8.28 encodes both high-to-low cancellation patterns
using windows of three adjacent columns. Each window's two tests
look for a continuing run, once with generate and kill in one role
and once with those roles exchanged. A set bit in
`unorderedSumPredictor` marks a break in both patterns. This gives
the position bound without choosing an operand order first.
Treat the three boundary sums separately. For example, subtracting
10 from 10 in four bits gives adder inputs 10 and 5, whose sum 15
produces a zero mask. Changing the subtrahend to 9 or 11 gives
adder input sums 16 or 14, each with mask one.
`unorderedSumPredictor_cancellation` states these cases directly.
-/

namespace FormalArithmetic.Add

/-- **Source:** Russinoff, Chapter 8, §8.3, Lemma 8.28.
**Definition:** Combine adjacent propagate/kill and propagate/generate comparisons to form
the low comparison word for leading-zero anticipation.
**Rationale:** Each three-column window checks whether either possible cancellation pattern
continues. A set output bit marks a break in both patterns.
**Formalization:** The input width is `w+1`, and the source's low `w`-bit slice is the output. -/
def unorderedSumPredictor {w : Nat} (x y : BitVec (w + 1)) : BitVec w :=
  let p := x ^^^ y
  let k := ~~~(x ||| y)
  let g := x &&& y
  let continuing (mask : BitVec (w + 1)) := ((p >>> 1) ^^^ mask) &&& (p ^^^ (mask <<< 1))
  (~~~(continuing k ||| continuing g)).setWidth w

private theorem notProp {n : Nat} (x y : BitVec n) : (~~~x ^^^ ~~~y) = x ^^^ y := by
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_not]
  cases x[i] <;> cases y[i] <;> decide

private theorem notKill {n : Nat} (x y : BitVec n) : ~~~(~~~x ||| ~~~y) = x &&& y := by
  ext i hi
  simp

private theorem bothWays {w : Nat} (x y : BitVec (w + 1)) :
    let u := orderedSumPredictor x y
    let v := orderedSumPredictor (~~~x) (~~~y)
    unorderedSumPredictor x y = ((u ||| (u >>> 1)) &&& (v ||| (v >>> 1))).setWidth w := by
  ext i hi
  simp only [unorderedSumPredictor, orderedSumPredictor, notProp, notKill,
    BitVec.getElem_setWidth, BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  have hi' : i < w + 1 := by omega
  have hnext : 1 + i < w + 1 := by omega
  simp only [hi', hnext, show ¬1 + i < 1 by omega, decide_true, decide_false,
    Bool.not_false, Bool.true_and, Nat.add_sub_cancel_left]
  grind only

private theorem exchange {w : Nat} (x y : BitVec (w + 1)) :
    unorderedSumPredictor (~~~x) (~~~y) = unorderedSumPredictor x y := by
  rw [bothWays, bothWays]
  simp only [BitVec.not_not, BitVec.and_comm]

private theorem differenceVec {n : Nat} (x y : BitVec n) :
    orderedSumPredictor x y ^^^ orderedSumPredictor (~~~x) (~~~y) = (~~~(x ^^^ y) <<< 1) := by
  have kg : ~~~(x ||| y) ^^^ (x &&& y) = ~~~(x ^^^ y) := by
    ext i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_not, BitVec.getElem_or, BitVec.getElem_and]
    cases x[i] <;> cases y[i] <;> decide
  rw [← kg, BitVec.shiftLeft_xor_distrib]
  simp only [orderedSumPredictor, notProp, notKill, BitVec.not_xor_left]
  ext i hi
  simp only [BitVec.getElem_xor]
  grind only

private theorem sameLeading {w : Nat} (x y : BitVec (w + 1))
    (carry : 2 ^ (w + 1) ≤ x.toNat + y.toNat)
    (belowTop : (orderedSumPredictor x y).toNat.log2 < w) :
    let u := orderedSumPredictor x y
    let z := unorderedSumPredictor x y
    z.toNat ≠ 0 ∧ z.toNat.log2 = u.toNat.log2 := by
  let u := orderedSumPredictor x y
  let v := orderedSumPredictor (~~~x) (~~~y)
  let z := unorderedSumPredictor x y
  let a := ~~~(x ^^^ y)
  let k := ~~~(x ||| y)
  let j := u.toNat.log2
  obtain ⟨sum, expr⟩ := orderedSumPredictor_difference x y carry
  change a.toNat = 2 * k.toNat + (_ + 1) at sum
  have greater : 2 * k.toNat < a.toNat := by omega
  change u.toNat = a.toNat ^^^ (2 * k.toNat) at expr
  have aBit := largerBitAtMismatch greater
  rw [← expr] at aBit
  change a.getLsbD j = true at aBit
  have uNz : u.toNat ≠ 0 := by
    intro h
    have hz : (a ^^^ (k <<< 1)) = 0#(w+1) := by
      change (~~~(x ^^^ y) ^^^ (k <<< 1)) = _
      rw [← BitVec.not_xor_left]
      apply BitVec.eq_of_toNat_eq
      exact h
    have eq := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.mp hz)
    have small : k.toNat * 2 < 2 ^ (w + 1) := by have := a.isLt; omega
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt small] at eq
    omega
  have uBit : u.getLsbD j = true := Nat.testBit_log2 uNz
  have upper := ((Nat.log2_eq_iff uNz).mp rfl).2
  have uClear : u.getLsbD (j + 1) = false := Nat.testBit_lt_two_pow upper
  have marker := congrArg (fun t : BitVec (w + 1) => t.getLsbD (j + 1)) (differenceVec x y)
  change (u ^^^ v).getLsbD (j + 1) = (a <<< 1).getLsbD (j + 1) at marker
  have inside : j + 1 < w + 1 := by change j < w at belowTop; omega
  have vBit : v.getLsbD (j + 1) = true := by
    simpa only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, uClear, Bool.false_xor, inside,
      show ¬j + 1 < 1 by omega, decide_true, decide_false, Bool.not_false, Bool.true_and,
      Nat.add_one_sub_one, aBit] using marker
  have zBit : z.getLsbD j = true := by
    change (unorderedSumPredictor x y).getLsbD j = true
    rw [bothWays]
    change (BitVec.setWidth w ((u ||| (u >>> 1)) &&& (v ||| (v >>> 1)))).getLsbD j = true
    simp [show j < w from belowTop, uBit, Nat.add_comm 1 j, vBit]
  have lower : 2 ^ j ≤ z.toNat := Nat.ge_two_pow_of_testBit zBit
  have bound : z.toNat < 2 ^ (j + 1) := by
    have right : (u >>> 1).toNat < 2 ^ (j + 1) := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) upper
    have orBound := Nat.or_lt_two_pow upper right
    have bounded := Nat.and_le_left (n := (u ||| (u >>> 1)).toNat) (m := (v ||| (v >>> 1)).toNat)
    have lowBound := Nat.mod_le (((u ||| (u >>> 1)) &&& (v ||| (v >>> 1))).toNat) (2 ^ w)
    change (unorderedSumPredictor x y).toNat < _
    rw [bothWays, BitVec.toNat_setWidth]
    simp only [BitVec.toNat_and] at lowBound ⊢
    rw [← BitVec.toNat_or] at orBound
    exact Nat.lt_of_le_of_lt lowBound (Nat.lt_of_le_of_lt bounded orBound)
  have nonzero : z.toNat ≠ 0 := by have := Nat.two_pow_pos j; omega
  exact ⟨nonzero, (Nat.log2_eq_iff nonzero).mpr ⟨lower, bound⟩⟩

private theorem complementSum {n : Nat} (x y : BitVec n) :
    (~~~x).toNat + (~~~y).toNat + (x.toNat + y.toNat) = 2 * 2 ^ n - 2 := by
  simp only [BitVec.toNat_not]
  have := x.isLt
  have := y.isLt
  omega

private theorem atThreshold {w : Nat} (x y : BitVec (w+1)) (hw : 0 < w)
    (hs : x.toNat + y.toNat = 2 ^ (w+1)) : (unorderedSumPredictor x y).toNat = 1 := by
  have hu := (orderedSumPredictor_correct x y (Nat.le_of_eq hs.symm)).1 (by omega)
  have h := sameLeading x y (Nat.le_of_eq hs.symm) (by simpa [hu] using hw)
  have hl := h.2
  rw [hu, show (1 : Nat).log2 = 0 by decide] at hl
  have := (Nat.log2_lt h.1).mp (show (unorderedSumPredictor x y).toNat.log2 < 1 by omega)
  omega

/-- **Source:** Russinoff, Chapter 8, §8.3, Lemma 8.28 (1–2).
**Statement:** At the carry threshold minus one the predictor vanishes. At the adjacent
totals the predictor is one when the input has at least two bits.
**Proof:** A sum of all ones makes the inputs complementary; the ordered marker vanishes.
At the threshold the ordered marker is one, and at the lower adjacent value complement both inputs.
**Formalization:** The natural sum retains the carry from the top column. -/
theorem unorderedSumPredictor_cancellation {w : Nat} (x y : BitVec (w + 1)) :
    let s := x.toNat + y.toNat
    let m := 2 ^ (w + 1)
    let z := (unorderedSumPredictor x y).toNat
    (s = m - 1 → z = 0) ∧ (0 < w → s = m ∨ s = m - 2 → z = 1) := by
  constructor
  · intro hs
    have complement : y = ~~~x := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_not]
      have := x.isLt
      omega
    have vanished : orderedSumPredictor x y = 0#(w+1) := by
      rw [complement]
      simp [orderedSumPredictor]
      ext i hi
      simp only [BitVec.getElem_not, BitVec.getElem_xor, BitVec.getElem_zero]
      cases x[i] <;> decide
    rw [bothWays, vanished]
    simp
  · intro hw adjacent
    rcases adjacent with above | below
    · exact atThreshold x y hw above
    · rw [← exchange]
      apply atThreshold _ _ hw
      have := complementSum x y
      have pos : 2 ≤ 2 ^ (w + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos w; omega
      omega

private theorem highBounds {w : Nat} (x y : BitVec (w+1)) (hs : 2 ^ (w+1) < x.toNat + y.toNat)
    (headP : (x ^^^ y).msb = true) :
    let s := x.toNat + y.toNat - 2 ^ (w+1)
    let z := (unorderedSumPredictor x y).toNat
    2 ≤ z ∧ (z.log2 - 1 ≤ s.log2 ∧ s.log2 ≤ z.log2) ∧
      (z.log2 - 1 ≤ (s + 1).log2 ∧ (s + 1).log2 ≤ z.log2) := by
  let u := (orderedSumPredictor x y).toNat
  obtain ⟨sum, expr⟩ := orderedSumPredictor_difference x y (Nat.le_of_lt hs)
  have hmsb : (~~~(x ^^^ y)).msb = false := by simp [headP]
  have small := BitVec.msb_eq_false_iff_two_mul_lt.mp hmsb
  rw [Nat.pow_succ] at small
  have uSmall : u < 2 ^ w := by
    change (orderedSumPredictor x y).toNat < _
    rw [expr]
    apply Nat.xor_lt_two_pow <;> omega
  obtain ⟨uTwo, l₁, l₂⟩ := (orderedSumPredictor_correct x y (Nat.le_of_lt hs)).2 (by omega)
  change 2 ≤ u at uTwo
  obtain ⟨nonzero, same⟩ := sameLeading x y (Nat.le_of_lt hs) ((Nat.log2_lt (by omega : u ≠ 0)).mpr uSmall)
  change (unorderedSumPredictor x y).toNat.log2 = u.log2 at same
  have high : 1 ≤ u.log2 := (Nat.le_log2 (by omega)).mpr uTwo
  have zTwo := (Nat.le_log2 nonzero).mp (show 1 ≤ (unorderedSumPredictor x y).toNat.log2 by omega)
  exact ⟨zTwo, same.symm ▸ l₁, same.symm ▸ l₂⟩

/-- **Source:** Russinoff, Chapter 8, §8.3, Lemma 8.28 (3–4).
**Statement:** If the high propagate bit is set and the sum is outside the three cancellation
cases, the one predictor bounds the leading index within one position for both incoming carries.
**Proof:** Above the carry threshold, the two-way mask preserves the highest ordered mismatch.
Complementing both inputs swaps generate and kill and converts the lower case to the upper one.
**Formalization:** Below the threshold the two magnitudes are the complements of the two low
sums; above it they are the low sums themselves. Each pair is expressed in increasing order. -/
theorem unorderedSumPredictor_correct {w : Nat} (x y : BitVec (w + 1))
    (headP : (x ^^^ y).msb = true) :
    let s := x.toNat + y.toNat
    let m := 2 ^ (w + 1)
    let z := (unorderedSumPredictor x y).toNat
    let bounds := fun t : Nat => 2 ≤ z ∧
      (z.log2 - 1 ≤ t.log2 ∧ t.log2 ≤ z.log2) ∧
      (z.log2 - 1 ≤ (t + 1).log2 ∧ (t + 1).log2 ≤ z.log2)
    (m < s → bounds (s - m)) ∧ (s < m - 2 → bounds (m - 2 - s)) := by
  constructor
  · intro hs
    exact highBounds x y hs headP
  · intro hs
    have comp := complementSum x y
    have pos : 2 ≤ 2 ^ (w + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos w; omega
    have hc : 2 ^ (w + 1) < (~~~x).toNat + (~~~y).toNat := by omega
    have hb := highBounds (~~~x) (~~~y) hc (by simpa only [notProp] using headP)
    have low : (~~~x).toNat + (~~~y).toNat - 2 ^ (w + 1) =
        2 ^ (w + 1) - 2 - (x.toNat + y.toNat) := by omega
    simpa only [exchange, low] using hb

end FormalArithmetic.Add
