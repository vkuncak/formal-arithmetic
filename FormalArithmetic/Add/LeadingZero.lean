import Init.Data.BitVec.Lemmas
import Init.Omega

/-!
# A tree for counting leading zeroes

A normalizer needs a shift amount as a binary number. To produce it
from a mask, a tree asks first whether the whole upper half is zero.
If so, skip that half and use the count from the lower half. Otherwise
the upper half contains the leading one and supplies the count. In
Russinoff’s Definition 8.9 each segment carries a zero flag and a count.
When two equal-width segments are joined, the upper flag supplies the
new high count bit. A single-bit segment needs only its flag.

For example, `00000101₂` has a zero upper nibble. The high count bit
contributes four, and the lower nibble contributes one, for a total of five.
The count field is meaningful on nonzero words. The flag detects an all-zero
word even though its full width cannot be represented in the count field.

## Turn a mask into a shift amount

The anticipation circuits return a bit mask. A normalization
shifter needs the index of its first one from the high end.
`leadingZeroTree` implements the counter in Definition 8.9 of
Russinoff. Each internal node uses an AND for the new zero flag
and a multiplexer for the count from its children. Both children
can compute in parallel, so a word of width $2^d$ gives $d$ levels
of combining cells. If the high half is zero, the count has its
new high bit set and the lower child supplies the remaining bits.
`leadingZeroTree_correct` proves this count equals the number of
positions above the highest one when the mask is nonzero.

For a five-bit mask `00101₂`, append three zeros at the low
end to get the eight-bit string `00101000₂`. The highest one
moves from index 2 to index 5. Two zeros still precede it, because
the width and the index have increased by the same amount.
This is the padding rule proved by `leadingZeroTree_rightPad`,
and the zero flag lets the caller handle a vanishing input before
using the returned count.
-/

namespace FormalArithmetic.Add

private def countSegment : (depth : Nat) → Nat → Bool × BitVec depth
  | 0, bits => (bits == 0, 0)
  | depth + 1, bits =>
    let maskBase := 2 ^ (2 ^ depth)
    let upper := countSegment depth (bits / maskBase)
    let lower := countSegment depth (bits % maskBase)
    (upper.1 && lower.1, BitVec.cons upper.1 (if upper.1 then lower.2 else upper.2))

/-- **Source:** Russinoff, Chapter 8, §8.4, Definition 8.9.
**Definition:** Return a zero flag and the count field of the binary tree for a word of width
`2 ^ depth`.
**Rationale:** Each tree level appends one count bit and doubles the segment width.
**Formalization:** The children receive the upper and lower halves of the unsigned word. -/
def leadingZeroTree (depth : Nat) (x : BitVec (2 ^ depth)) : Bool × BitVec depth :=
  countSegment depth x.toNat

private theorem log2_of_upper {x half : Nat} (h : x / 2 ^ half ≠ 0) :
    x.log2 = (x / 2 ^ half).log2 + half := by
  have hx : x ≠ 0 := by intro hx; simp [hx] at h
  obtain ⟨hl, hu⟩ := (Nat.log2_eq_iff h).mp rfl
  apply (Nat.log2_eq_iff hx).mpr
  constructor
  · rw [Nat.pow_add]
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos half)).mp hl
  · rw [show (x / 2 ^ half).log2 + half + 1 = ((x / 2 ^ half).log2 + 1) + half by omega,
      Nat.pow_add]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos half)).mp hu

private theorem countSegment_correct (depth x : Nat) (bounded : x < 2 ^ (2 ^ depth)) :
    ((countSegment depth x).1 = true ↔ x = 0) ∧
    (x ≠ 0 → (countSegment depth x).2.toNat + x.log2 + 1 = 2 ^ depth) := by
  induction depth generalizing x with
  | zero =>
    have : x = 0 ∨ x = 1 := by simp at bounded; omega
    rcases this with rfl | rfl <;> decide
  | succ depth ih =>
    let half := 2 ^ depth
    let base := 2 ^ half
    have pos : 0 < base := Nat.two_pow_pos _
    have widthEq : 2 ^ (depth + 1) = half + half := by simp [half, Nat.pow_succ, Nat.mul_two]
    rw [widthEq, Nat.pow_add] at bounded
    have hUpper : x / base < base := (Nat.div_lt_iff_lt_mul pos).mpr bounded
    obtain ⟨uz, uc⟩ := ih (x / base) hUpper
    obtain ⟨lz, lc⟩ := ih (x % base) (Nat.mod_lt _ pos)
    change (((countSegment depth (x / base)).1 && (countSegment depth (x % base)).1) = true ↔ _) ∧ _
    constructor
    · rw [Bool.and_eq_true, uz, lz]
      constructor
      · rintro ⟨hu, hl⟩
        simpa [hu, hl] using (Nat.mod_add_div x base).symm
      · rintro rfl
        simp
    · intro hx
      change (BitVec.cons (countSegment depth (x / base)).1
        (if (countSegment depth (x / base)).1 then (countSegment depth (x % base)).2
         else (countSegment depth (x / base)).2)).toNat + x.log2 + 1 = _
      rw [widthEq, BitVec.toNat_cons', Nat.shiftLeft_eq]
      by_cases upperZero : x / base = 0
      · have small : x < base := by
          simpa using (Nat.div_lt_iff_lt_mul pos).mp (by omega : x / base < 1)
        have rem := Nat.mod_eq_of_lt small
        simp only [uz.mpr upperZero, ↓reduceIte, rem]
        have count := lc (by simpa [rem] using hx)
        rw [rem] at count
        simp only [Bool.toNat_true, Nat.one_mul]
        change (countSegment depth x).2.toNat + x.log2 + 1 = half at count
        change half + (countSegment depth x).2.toNat + x.log2 + 1 = half + half
        omega
      · have flag : (countSegment depth (x / base)).1 = false :=
          Bool.eq_false_iff.mpr (fun hz => upperZero (uz.mp hz))
        have expo := log2_of_upper (half := half) upperZero
        have count := uc upperZero
        change x.log2 = (x / base).log2 + half at expo
        simp only [flag, Bool.false_eq_true, ↓reduceIte, expo]
        simp only [Bool.toNat_false, Nat.zero_mul, Nat.zero_add]
        change (countSegment depth (x / base)).2.toNat + (x / base).log2 + 1 = half at count
        omega

/-- **Source:** Russinoff, Chapter 8, §8.4, Lemma 8.29 and its segment invariant.
**Statement:** The tree detects zero exactly. For a nonzero word the returned count is its width
minus one minus the index of the highest set bit.
**Proof:** Induct on tree depth. When the upper half is nonzero, division by its place value
lowers the binary exponent by the half-width. When it is zero, the lower half is the whole value.
**Formalization:** State the count equation using addition to avoid truncated subtraction. -/
theorem leadingZeroTree_correct (depth : Nat) (x : BitVec (2 ^ depth)) :
    ((leadingZeroTree depth x).1 = true ↔ x.toNat = 0) ∧
    (x.toNat ≠ 0 → (leadingZeroTree depth x).2.toNat + x.toNat.log2 + 1 = 2 ^ depth) :=
  countSegment_correct depth x.toNat x.isLt

/-- **Source:** Russinoff, Chapter 8, §8.4, padding before Definition 8.9.
**Statement:** Append zero bits on the right to bring any nonzero word to a power-of-two width.
The tree returns its original leading-zero count.
**Proof:** Right padding raises both the width and the highest set bit index by the same amount.
**Formalization:** The width equality states exactly how much padding is required. -/
theorem leadingZeroTree_rightPad {w pad depth : Nat} (hw : w + pad = 2 ^ depth)
    (x : BitVec w) (hx : x.toNat ≠ 0) :
    (leadingZeroTree depth ((x ++ 0#pad).cast hw)).2.toNat + x.toNat.log2 + 1 = w := by
  let padded := (x ++ 0#pad).cast hw
  have value : padded.toNat = x.toNat * 2 ^ pad := by
    simp only [padded, BitVec.toNat_cast, BitVec.toNat_append_eq_mul_add, BitVec.toNat_zero,
      Nat.add_zero]
  have quotient : padded.toNat / 2 ^ pad = x.toNat := by
    rw [value, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have expo := log2_of_upper (x := padded.toNat) (half := pad) (by simpa [quotient] using hx)
  rw [quotient] at expo
  have count := (leadingZeroTree_correct depth padded).2 (by
    rw [value]
    exact Nat.mul_ne_zero hx (Nat.ne_of_gt (Nat.two_pow_pos _)))
  change (leadingZeroTree depth padded).2.toNat + x.toNat.log2 + 1 = w
  omega

end FormalArithmetic.Add
