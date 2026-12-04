import FormalArithmetic.Add.CarrySave

/-!
# Predicting the low zero bits of a sum

The low bits of an addition can be tested for zero before carries have
propagated. Compute the XOR of the two operands. Compute their OR, shift
it up one bit, and fill the vacated bit with the incoming carry. XOR the
two results. The new word and the exact sum have the same zero low
prefixes, so their least set bit occurs at the same position, if any.

For example, with four-bit inputs 3 and 5 and carry zero, the sum is 8
and the predicted word is `6 ^^^ 14 = 8`. For inputs 2 and 3 and carry
zero, the sum is 5 and the predictor is 7. Both now end in a set bit.
-/

namespace FormalArithmetic.Add

/-- **Source:** Russinoff, Chapter 8, §8.1, Lemma 8.3.
**Definition:** Form the carry-independent word whose low zero prefixes predict those of a sum.
**Rationale:** Shift the operand OR up by one place and compare it bitwise with their XOR.
**Formalization:** Concatenating the carry-in and discarding the high bit realizes
`(2 * (x OR y)) OR cin` at the original width. -/
def trailingZeroPredictor {w : Nat} (x y : BitVec w) (cin : Bool) : BitVec w :=
  (x ^^^ y) ^^^ ((x ||| y).concat cin).setWidth w

/-- **Source:** Russinoff, Chapter 8, §8.1, Lemma 8.8.
**Statement:** The two unsigned operands plus their bitwise XOR equal twice their OR.
**Proof:** A 3:2 compressor on the operands and their XOR has zero parity and their OR as
its majority word. Substitute these two values into its exact weighted-sum identity.
**Formalization:** Use natural numbers for all word values, retaining the high carry. -/
theorem sum_add_xor {w : Nat} (x y : BitVec w) :
    x.toNat + y.toNat + (x ^^^ y).toNat = 2 * (x ||| y).toNat := by
  have maj : (compress3 x y (x ^^^ y)).2 = x ||| y := by
    ext i hi
    simp only [compress3, BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_xor]
    cases x[i] <;> cases y[i] <;> decide
  have parity : (compress3 x y (x ^^^ y)).1 = 0#w := by simp [compress3]
  simpa only [parity, maj, BitVec.toNat_zero, Nat.zero_add] using compress3_correct x y (x ^^^ y)

/-- **Source:** Russinoff, Chapter 8, §8.1, Lemma 8.3.
**Statement:** For every prefix width up to the word width, the predicted word's low bits are
all zero exactly when the unsigned sum with carry is divisible by that power of two.
**Proof:** Compress `x`, `y`, and their XOR. Parity vanishes and majority is their OR, hence
twice their OR is the exact sum of the three. Reduce this identity modulo the prefix width.
**Formalization:** The prefix length may be zero or the whole width. The comparison sum uses
natural numbers so no overflow assumption is needed. -/
theorem trailingZeroPredictor_correct {w : Nat} (x y : BitVec w) (cin : Bool)
    (k : Nat) (hk : k ≤ w) :
    (trailingZeroPredictor x y cin).setWidth k = 0#k ↔
      (x.toNat + y.toNat + cin.toNat) % 2 ^ k = 0 := by
  let p := x ^^^ y
  have identity : ((x ||| y).concat cin).toNat = x.toNat + y.toNat + cin.toNat + p.toNat := by
    have hc := sum_add_xor x y
    rw [BitVec.toNat_concat]
    change x.toNat + y.toNat + p.toNat = 2 * (x ||| y).toNat at hc
    omega
  rw [trailingZeroPredictor, BitVec.setWidth_xor, BitVec.xor_eq_zero_iff,
    BitVec.setWidth_setWidth_of_le _ hk]
  change BitVec.setWidth k p = _ ↔ _
  have low {n : Nat} (v : BitVec n) : v.setWidth k = BitVec.ofNat k v.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [low p, low ((x ||| y).concat cin)]
  rw [identity, BitVec.ofNat_add, BitVec.self_eq_add_left]
  change BitVec.ofNat k (x.toNat + y.toNat + cin.toNat) = 0#k ↔ _
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_zero]

end FormalArithmetic.Add
