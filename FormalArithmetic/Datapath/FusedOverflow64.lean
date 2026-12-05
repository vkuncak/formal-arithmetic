import FormalArithmetic.Datapath.UnroundedRecord64
import FormalArithmetic.Datapath.NearFar64

/-!
# Adding a binary64 addend to an overflowing product

Could an addend rescue a product that is too large for binary64?
For instance, the product $2^{512} \cdot 2^{512}$ is unrepresentable,
yet adding $-2^{1023}$ leaves exactly $2^{1023}$. The multiplier can
signal an unconditional overflow only when it has ruled out even this
kind of cancellation. Its exponent-overflow wire certifies a product
magnitude of at least
$2^{1025}$, while every finite addend has magnitude strictly below
$2^{1024}$. Even cancellation leaves a result beyond $2^{1024}$, with the
sign of the product. The adder can therefore select its overflow result
directly from the product sign and rounding mode. This includes the directed
modes that return a largest finite value.
-/

set_option autoImplicit false

namespace FormalArithmetic.Datapath

open FormalArithmetic.Float FormalArithmetic.ISA

/-- **Source:** Russinoff §16.4, Lemma 16.8(d), and §§17.1 and 17.6, fused overflow.
**Statement:** Given the multiplier's exponent-overflow bit, any finite-sized addend yields the same architectural result as the signed binary64 overflow threshold.
**Proof:** The product is at least twice the threshold in magnitude. Adding a quantity smaller than the threshold preserves its sign and leaves a magnitude above the threshold.
**Formalization:** The identity compares the encoded result and FPSCR for every rounding mode. -/
theorem fusedOverflow64_correct (r : BitVec 32) (z : Bool) (x : Rat) (p : Product64)
    (huge : (unroundedRecord64 p).exponentOverflow = true) (finite : x.abs < binaryScale 1024) :
    Arm.finish .double r z (x+p.value) =
      Arm.finish .double r z (NearFar64.signed p.negative (binaryScale 1024)) := by
  let d := binaryScale 1024
  have dp : 0 < d := binaryScale_pos _
  have twice : binaryScale 1025 = d+d := by
    rw [show (1025 : Int) = 1+1024 by decide, binaryScale_add, show binaryScale 1 = (1:Rat)+1 by decide +kernel,
      Rat.add_mul,Rat.one_mul]
  have hp := unroundedRecord64_overflow p huge
  rw [twice] at hp
  have xbounds : -d<x ∧ x<d := by
    by_cases pos : 0 ≤ x
    · rw [Rat.abs_of_nonneg pos] at finite
      exact ⟨by grind,finite⟩
    · rw [Rat.abs_of_nonpos (by grind)] at finite
      change -x < d at finite
      grind
  have nz : p.coefficient.toNat ≠ 0 := by
    intro zero
    simp [unroundedRecord64,zero] at huge
  have sign := (unroundedRecord64_sign p).2 nz
  cases sn : p.negative
  · have pp : 0 ≤ p.value := Rat.not_lt.mp (by intro h; have := sign.mpr h; simp_all)
    rw [Rat.abs_of_nonneg pp] at hp
    have gt : d < x+p.value := by grind
    have pos := Std.lt_trans dp gt
    apply Arm.finish_big
    · rw [Rat.abs_of_nonneg (Rat.le_of_lt pos)]
      exact Rat.le_of_lt gt
    · exact (Rat.abs_of_nonneg (Rat.le_of_lt dp)).symm ▸ Rat.le_refl
    · change x+p.value<0 ↔ d<0
      grind
  · have pp : p.value < 0 := sign.mp sn
    rw [Rat.abs_of_nonpos (Rat.le_of_lt pp)] at hp
    have neg : x+p.value < -d := by grind
    have lt : x+p.value < 0 := by grind
    apply Arm.finish_big
    · rw [Rat.abs_of_nonpos (Rat.le_of_lt lt)]
      change d ≤ -(x+p.value)
      grind
    · change d ≤ (-d).abs
      rw [Rat.abs_neg,Rat.abs_of_nonneg (Rat.le_of_lt dp)]
      exact Rat.le_refl
    · change x+p.value<0 ↔ -d<0
      grind

end FormalArithmetic.Datapath
