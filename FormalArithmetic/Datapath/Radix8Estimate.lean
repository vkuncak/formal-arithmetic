import FormalArithmetic.Datapath.Radix8

/-!
# Predicting the second radix-8 estimate

In a pair of quotient decisions the second digit depends on the first.
The high bits used in the second comparison can start forming while the
first digit is still being chosen. Section 18.3 exploits this by splitting
the estimate into a part that depends only on the old rows and a correction
for the selected multiple. Start with two 65-bit carry-save rows. Adding their upper twelve bits with a carry-in of one and
dropping the low bit yields an 11-bit prediction. As soon as the next
digit selects its divisor multiple, a second short adder combines the
prediction with high bits of the adjusted multiple. Its top ten bits
drive the same comparison table as the direct residual estimate.

Why can the selector trust these approximate carries? In the integer
scale of Eq. (18.3), the first operation loses less than $2^{54}$.
The next radix shift multiplies that error by eight. The second short
addition loses at most $2^{57}$, and a complemented divisor multiple
can contribute one unit. Since these quantities are integers, the total
error stays strictly below $2^{58}$, one unit at the selector input.

The feedback interface supplies the modular representation of the
updated remainder. Once this relation holds, `lookahead_accurate`
establishes the short path's input contract for `cycle_bound`.
-/

namespace FormalArithmetic.Datapath.Radix8
open FormalArithmetic.SRT

/-- **Source:** Russinoff §18.3, Lemma 18.6(b), ComputeRS11.
**Definition:** Form the first look-ahead estimate from high slices of the carry-save sum.
**Rationale:** The increment before dropping one bit approximates the carry from omitted columns.
**Formalization:** The intermediate sum has width 12, and the retained estimate has width 11. -/
def estimate11 (sigma chi : BitVec 65) : BitVec 11 :=
  ((sigma.extractLsb' 53 12) + (chi.extractLsb' 53 12) + 1).extractLsb' 1 11

/-- **Source:** Russinoff §18.3, Lemma 18.6(b), second short sum.
**Definition:** Combine the previous 11-bit estimate with the high bits of the adjusted divisor multiple.
**Rationale:** The result supplies the next signed quotient-digit comparison before the full remainder is available.
**Formalization:** The adjusted multiple has the one's-complement offset of the RTL. -/
def estimate10 (rs11 : BitVec 11) (adjusted : BitVec 71) : BitVec 10 :=
  (rs11 + adjusted.extractLsb' 57 11 + 1).extractLsb' 1 10

private theorem estimate11_bits (sigma chi : BitVec 65) :
    estimate11 sigma chi = BitVec.ofInt 11 ((((sigma.toNat : Int)/2^53)+((chi.toNat : Int)/2^53)+1)/2) := by
  let p := (sigma.toNat : Int)/2^53
  let n := (chi.toNat : Int)/2^53
  have sp : sigma.extractLsb' 53 12 = BitVec.ofInt 12 p := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt, p]
    omega
  have sn : chi.extractLsb' 53 12 = BitVec.ofInt 12 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt, n]
    omega
  unfold estimate11
  rw [sp, sn, show (1 : BitVec 12)= BitVec.ofInt 12 1 by rfl, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  change _ = BitVec.ofInt 11 ((p+n+1)/2)
  generalize p+n+1=u
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt]
  omega

private theorem estimate10_bits (m : Int) (adjusted : BitVec 71) :
    estimate10 (BitVec.ofInt 11 m) adjusted =
      BitVec.ofInt 10 ((m+(adjusted.toNat : Int)/2^57+1)/2) := by
  let d := (adjusted.toNat : Int)/2^57
  have b : adjusted.extractLsb' 57 11 = BitVec.ofInt 11 d := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt, d]
    omega
  unfold estimate10
  rw [b, show (1 : BitVec 11)= BitVec.ofInt 11 1 by rfl, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  change _ = BitVec.ofInt 10 ((m+d+1)/2)
  generalize m+d+1=u
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt]
  omega

/-- **Source:** Russinoff §18.3, Lemma 18.6(b), second estimate path.
**Statement:** The two short additions approximate the updated remainder within one unit of the RS10 grid.
**Proof:** Bound the error of the 12-bit addition by one 54-bit unit, and that of the next addition by half of a 58-bit unit. Combine the errors across the factor-of-eight shift.
**Formalization:** The Boolean correction records the omitted unit of a complemented divisor multiple. The signed range bounds prevent wrap at the table input. -/
theorem lookahead_error (sigma chi : BitVec 65) (adjusted : BitVec 71) (carry : Bool)
    (r wrap : Int)
    (rep : r = 8*((sigma.toNat : Int)+chi.toNat) + adjusted.toNat + carry.toNat + 2^68*wrap)
    (low : -(2^67-2^58) < r) (high : r < 2^67-2^58) :
    let estimate := (estimate10 (estimate11 sigma chi) adjusted).toInt;
    -(2^58) < r-2^58*estimate ∧ r-2^58*estimate < 2^58 := by
  let p : Int := sigma.toNat
  let n : Int := chi.toNat
  let d : Int := adjusted.toNat
  let m := (p/2^53+n/2^53+1)/2
  let s := (m+d/2^57+1)/2
  let e := s+2^10*wrap
  have first : -(2^54) < p+n-2^54*m ∧ p+n-2^54*m < 2^54 := by dsimp [m]; omega
  have second : -(2^57) ≤ 2^57*m+d-2^58*s ∧ 2^57*m+d-2^58*s ≤ 2^57 := by
    dsimp [s]; omega
  change r = 8*(p+n)+d+carry.toNat+2^68*wrap at rep
  have off : carry.toNat ≤ 1 := by cases carry <;> decide
  have diff : -(2^58) < r-2^58*e ∧ r-2^58*e < 2^58 := by dsimp [e]; omega
  have bits : estimate10 (estimate11 sigma chi) adjusted = BitVec.ofInt 10 e := by
    rw [estimate11_bits, estimate10_bits]
    change BitVec.ofInt 10 s = BitVec.ofInt 10 (s + 2^10*wrap)
    rw [BitVec.ofInt_add, BitVec.ofInt_mul]
    change _ = _ + 0 * _
    simp
  rw [bits, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  exact diff

/-- **Source:** Russinoff §18.3, Lemma 18.6(a,b), second digit selector.
**Statement:** The predicted RS10 meets the same selector contract used in the paired-cycle theorem.
**Proof:** Rescale the integer error bound using the 67 fractional places of the decoded residual.
**Formalization:** The carry-save inputs and adjusted multiple enter at the boundary of the look-ahead logic. -/
theorem lookahead_accurate (sigma chi : BitVec 65) (adjusted : BitVec 71) (carry : Bool)
    (s : State) (r wrap : Int)
    (rep : r = 8*((sigma.toNat : Int)+chi.toNat) + adjusted.toNat + carry.toNat + 2^68*wrap)
    (low : -(2^67-2^58) < r) (high : r < 2^67-2^58)
    (decode : s.remainder = (r : Rat)/2^67) :
    Accurate s (estimate10 (estimate11 sigma chi) adjusted).toInt := by
  obtain ⟨lo, hi⟩ := lookahead_error sigma chi adjusted carry r wrap rep low high
  let e := (estimate10 (estimate11 sigma chi) adjusted).toInt
  have l : -(2^58 : Rat) < (r : Rat)-2^58*(e : Rat) := by
    simpa only [Rat.intCast_neg, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_pow,
      Rat.intCast_ofNat] using Rat.intCast_lt_intCast.mpr lo
  have h : (r : Rat)-2^58*(e : Rat) < (2^58 : Rat) := by
    simpa only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat]
      using Rat.intCast_lt_intCast.mpr hi
  unfold Accurate
  rw [decode]
  change (e : Rat) - 1 ≤ 64*(8*((r : Rat)/2^67)) ∧ _
  grind

end FormalArithmetic.Datapath.Radix8
