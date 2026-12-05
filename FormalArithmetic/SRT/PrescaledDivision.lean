import FormalArithmetic.SRT.Division

/-!
# Radix-4 division from normalized significands

Multiplying both inputs by the same positive number leaves their
quotient unchanged. The radix-4 divider uses this freedom to move
every divisor near one, where a single set of four thresholds suffices.
The first three fractional bits select one of eight scaling factors.
The new divisor lies between $63/64$ and $9/8$. For instance, $7/4$
selects row six and the multiplier $9/16$, producing $63/64$ at the
bottom of that range.

## Work done before the digit loop

In this example the scaling operation is a sum of two shifts, since
$9/16=1/2+1/16$. Applied to a dividend of $7/8$, it gives $63/128$.
The scaled pair is $(63/128,63/64)$ and the exact quotient is still
$1/2$. A single row in the digit loop suffices because the multiplier
moves each divisor bin into the common interval checked by the table.

`prescale4Bin` implements the three-bit lookup in Russinoff §10.2,
Figure 10.1. `prescale4_selected` proves the range of the scaled
divisor (Eq. (10.9)), and `div4Prescaled` connects that lookup to the
radix-4 loop. Its contract `div4Prescaled_error` bounds the difference
from the **original** quotient using the current digit place and the
factor $2/3$.
-/

namespace FormalArithmetic.SRT

/-- **Source:** §10.2, Figure 10.1.
**Definition:** Index the prescaling table by the first three fractional bits of a normalized divisor.
**Rationale:** With input in $[1,2)$, the floored offset lies between zero and seven.
**Formalization:** Reduction modulo eight makes the lookup total. The range proof removes
the reduction for normalized inputs. -/
def prescale4Bin (d : Rat) : Fin 8 := Fin.ofNat 8 (8*(d-1)).floor.toNat

/-- **Source:** Figure 10.1, Eq. (10.9).
**Statement:** The selected multiplier is positive and maps the given normalized divisor
into the certified prescaled interval.
**Proof:** Reconstruct the divisor bin from its floor and apply the endpoint certificate.
**Formalization:** Keep the first and last representable bin boundaries explicit. -/
theorem prescale4_selected (d : Rat) (lo : 1 ≤ d) (hi : d < 2) :
    let m := prescale4 (prescale4Bin d)
    0 < m ∧ 63/64 ≤ m*d ∧ m*d ≤ 9/8 := by
  let z := (8*(d-1)).floor
  have zl : 0 ≤ z := Rat.le_floor_iff.mpr (by grind)
  have zh : z < 8 := Rat.floor_lt_iff.mpr (by grind)
  have val : (prescale4Bin d).val = z.toNat := Nat.mod_eq_of_lt (by omega)
  have eq := congrArg (fun n : Int => (n : Rat)) (Int.toNat_of_nonneg zl)
  simp only [Rat.intCast_natCast] at eq
  have l := Rat.floor_le (8*(d-1))
  have h := Rat.lt_floor_add_one (8*(d-1))
  change (z : Rat) ≤ 8*(d-1) at l
  change 8*(d-1) < ((z+1 : Int) : Rat) at h
  simp only [Rat.intCast_add,Rat.intCast_one] at h
  have pos : ∀ b : Fin 8, 0 < prescale4 b := by decide +kernel
  exact ⟨pos _, prescale4_range _ _ (by rw [val,eq]; grind) (by rw [val,eq]; grind)⟩

/-- **Source:** §10.2, prescaling followed by Lemma 10.7.
**Definition:** Compute the prescaling multiplier once and feed the two scaled operands into
the radix-4 divider.
**Rationale:** Sharing one positive factor leaves the mathematical quotient unchanged.
**Formalization:** The driver accepts a normalized divisor and an unscaled dividend. -/
def div4Prescaled (x d : Rat) (j : Nat) : State :=
  let m := prescale4 (prescale4Bin d)
  div4 (m*x) (m*d) j

private theorem cancel_scale (m x d : Rat) (mp : 0 < m) (dp : 0 < d) : m*x/(m*d) = x/d := by
  have ds := Rat.mul_pos mp dp
  have a := Rat.div_mul_cancel (a := x) (Rat.ne_of_gt dp)
  have b := Rat.div_mul_cancel (a := m*x) (Rat.ne_of_gt ds)
  have eq : (x/d)*(m*d) = m*x := by
    rw [show (x/d)*(m*d) = m*((x/d)*d) by grind,a]
  apply Rat.le_antisymm
  · apply Rat.le_of_mul_le_mul_right (c := m*d) _ ds; rw [eq,b]; exact Rat.le_refl
  · apply Rat.le_of_mul_le_mul_right (c := m*d) _ ds; rw [eq,b]; exact Rat.le_refl

/-- **Source:** §10.2, Eq. (10.9) and Lemma 10.7.
**Statement:** The entire prescaling and radix-4 loop approximates the original quotient
within two thirds of the current digit place at every iteration.
**Proof:** Use positivity and the certified range of the selected factor to apply the
prescaled divider theorem. Cancel the common positive factor in its quotient.
**Formalization:** Only normalized input ranges and the iteration count are required. -/
theorem div4Prescaled_error (x d : Rat) (dl : 1 ≤ d) (dh : d < 2)
    (xl : 0 < x) (xh : x < 2*d) (j : Nat) :
    let q := (div4Prescaled x d j).value
    q - (2/3)*(4*(1/4)^j) ≤ x/d ∧ x/d ≤ q + (2/3)*(4*(1/4)^j) := by
  let m := prescale4 (prescale4Bin d)
  obtain ⟨mp, ds0, ds1⟩ := prescale4_selected d dl dh
  change 0 < m at mp
  have dp : 0 < d := by grind
  have xsl := Rat.mul_pos mp xl
  have hi := Rat.mul_lt_mul_of_pos_left xh mp
  have bound := div4_error (m*x) (m*d) ds0 ds1 xsl (by grind) j
  rwa [cancel_scale m x d mp dp] at bound

end FormalArithmetic.SRT
