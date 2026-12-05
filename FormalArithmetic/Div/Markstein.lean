import FormalArithmetic.Div.CorrectionGrid
import FormalArithmetic.Div.FinalCorrection

/-!
# Markstein's final correction

How can a divider know when to stop refining? For normalized operands,
a preliminary quotient within one quotient place makes the subtraction
residual exactly representable. A sufficiently accurate reciprocal then
supplies the final correction. One fused rounding of that correction
gives the same result as rounding the mathematical quotient in the
requested mode.

## The two fused operations and their contract

First compute `fusedMulAdd` in nearest-even mode with operands
$-b,q,a$. Its output is the exact subtraction residual because the
preliminary quotient lies within one last-place step and all three
values have the required precision. Then compute the fused sum of
that residual times $y$ with the old $q$. This second rounding is
the only one that uses the caller's requested mode.

The two prerequisites play different roles. The distance from $q$
to the quotient controls the residual and its representability.
The bound on $|1-by|$ controls how much the second operation can
move the value across a rounding threshold. When $a=b$, the
residual is zero and the value is 1.

The theorem `finalCorrection` is Russinoff §11.2, Lemma 11.3
applied to the actual fused operations. The supporting checks are
`correction_residual_exact` and `finalCorrection_same_binade`.
`divsp_correct` and `divdp_correct` establish the prerequisites
from their respective schedules.

Harrison’s account of IA-64 division shows how a related final
correction theorem can justify several instruction schedules that use
the same fused hardware. [Formal Verification of IA-64 Division Algorithms](https://doi.org/10.1007/3-540-44659-1_15) ·
[Open paper](https://www.cl.cam.ac.uk/~jrh13/papers/hol00.pdf)
-/

namespace FormalArithmetic.Div
open FormalArithmetic.Float

/-- **Source:** Russinoff, §11.2, Lemma 11.3.
**Statement:** Computing the residual by nearest-even FMA and then applying the final FMA
in the chosen rounding mode gives the correctly rounded quotient.
**Proof:** Establish the residual's representability and the input and output binades.
Transfer all grid-boundary comparisons across the correction. Equal operands give zero residual.
**Formalization:** Both operations use the executable singly-rounded FMA. The exact residual
and local precision are supplied by the theorems in the correction-grid module. -/
theorem finalCorrection (p : Nat) (hp : 1 < p) (a b y q : Rat) (mode : RoundingMode)
    (a0 : 1 ≤ a) (a1 : a < 2) (b0 : 1 ≤ b) (b1 : b < 2)
    (ea : precisionExact a p) (eb : precisionExact b p) (eq : precisionExact q p)
    (faithful : (a/b-q).abs < binaryScale ((if b<a then 0 else -1 : Int)+1-p))
    (accurate : (1-b*y).abs < binaryScale (-(p : Int))) :
    fusedMulAdd mode p (fusedMulAdd .nearestEven p (-b) q a) y q =
      (roundPrecision mode p (a/b)).value := by
  have er := correction_residual_exact p hp a b q a0 a1 b0 b1 ea eb eq faithful
  obtain ⟨idx,hidx⟩ := (precisionExact_iff_grid ..).mp er
  have residual : fusedMulAdd .nearestEven p (-b) q a = a-b*q := by
    unfold fusedMulAdd
    rw [show -b*q+a = a-b*q by grind]
    exact congrArg Rounded.value (roundPrecision_onGrid .nearestEven p (a-b*q) idx hidx)
  rw [residual]
  unfold fusedMulAdd
  rw [show (a-b*q)*y+q = q+(a-b*q)*y by grind]
  rcases correction_binades p hp a b q a0 a1 b0 b1 ea eb eq faithful with ⟨same,one⟩ | ⟨ex,qe⟩
  · rw [same,one]
    congr 2
    have bp : b ≠ 0 := by grind
    have h := Rat.div_mul_cancel (a := b) bp
    grind
  · let e : Int := if b<a then 0 else -1
    have cs : e = 0 ∨ e = -1 := by dsimp [e]; split <;> simp
    exact congrArg Rounded.value (finalCorrection_same_binade p hp a b y q e a0 a1 b0 b1 ea eb eq cs
      ex qe faithful accurate mode)

end FormalArithmetic.Div
