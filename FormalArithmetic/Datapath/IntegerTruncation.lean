import FormalArithmetic.Datapath.IntegerPhases

/-!
# From stored integer quotient registers to a truncated magnitude

A redundant digit sequence can finish on either side of the exact quotient.
Suppose its magnitude prefix is 14 in units of the current grid. A
residual correction of $-1/3$ makes the exact magnitude $13+2/3$, whose
floor is 13. A correction of $1/3$ leaves the floor at 14. Knowing the
sign of the correction is enough because its magnitude is at most $4/7$
of one grid unit.

The phase invariant supplies this correction as the difference of the
two residual rows divided by the positive divisor, in the recurrence's
units. The circuit uses the known quotient sign to recover the magnitude
prefix from its 65-bit word. A negative residual selects the predecessor.
Otherwise the prefix itself is the floor. Discarding the surplus low bits
then gives the magnitude used to check the signed final selector of §19.4.
-/

namespace FormalArithmetic.Datapath.IntegerDivision
open FormalArithmetic.Datapath.Radix8 FormalArithmetic.SRT

/-- **Source:** Russinoff §19.4, Lemmas 19.17–19.20.
**Definition:** Read the unsigned magnitude of the signed quotient prefix and correct it using the decoded residual sign.
**Rationale:** The exact quotient on the fine grid differs from the stored magnitude prefix by strictly less than one unit.
**Formalization:** Negative signed prefixes are interpreted using modular negation on the same 65-bit word. -/
def fineFloor (neg : Bool) (s : PhaseRegs) : Int :=
  let q : Int := (if neg then -s.quot else s.quot).toNat
  if (s.rows.pos-s.rows.neg).toInt < 0 then q-1 else q

/-- **Source:** Russinoff §§19.3–19.4, Lemmas 19.15–19.20.
**Statement:** For at most 21 post-setup radix-8 digits the corrected word observation is the exact floor of the normalized quotient on the observed grid.
**Proof:** Identify the residual from its 71-bit difference, bound the unsigned prefix within 65 bits, and use the sign of the fractional error.
**Formalization:** Applies to all active clocks and both signs; 21 post-setup digits cover the longest 64-bit path. -/
theorem fineFloor_correct (neg : Bool) (x d : Rat) (dl : 1/2≤d) (dh : d<1) (xl : 0<x) (xh : x<2*d)
    (input div : BitVec 71) (divRep : d=(div.toNat : Rat)/2^67) (inputRep : x/8=(input.toNat : Rat)/2^67)
    (m c : Nat) (active : c≤(m+1)/2) (limit : completedDigits m c≤21) :
    fineFloor neg (phaseAt neg (div8Bin d) input div m c)=
      ((8 : Rat)^(completedDigits m c)*(x/d)).floor := by
  let j := completedDigits m c
  let s := phaseAt neg (div8Bin d) input div m c
  let k := (8 : Rat)^j
  let z := k*(x/d)
  obtain ⟨q,math,⟨lo,hi,r,now,_,dec,cur,_⟩,equ,qp,_⟩ :=
    phaseAt_correct neg x d dl dh xl xh input div divRep inputRep m c active
  change k*x=(q : Rat)*d+math.remainder at equ
  have dp : 0<d := by grind
  have kp : 0<k := Rat.pow_pos (by decide)
  have cap : k≤(8 : Rat)^21 := by
    have h := Nat.pow_le_pow_right (by decide : 0<8) limit
    dsimp [k,j]
    exact_mod_cast h
  have lr : -((2 : Rat)^70) ≤ (r : Rat) := by grind
  have hr : (r : Rat) < (2 : Rat)^70 := by grind
  have bits := decodedResidual s.rows.pos s.rows.neg r now (Rat.intCast_le_intCast.mp (by
    simpa only [Rat.intCast_neg,Rat.intCast_pow,Rat.intCast_ofNat] using lr))
    (Rat.intCast_lt_intCast.mp (by simpa only [Rat.intCast_pow,Rat.intCast_ofNat] using hr)) cur
  change s.quot=BitVec.ofInt 65 (if neg then -q else q) at qp
  have canon : (if neg then -s.quot else s.quot)=BitVec.ofInt 65 q := by
    rw [qp]; cases neg <;> simp [BitVec.ofInt_neg]
  have cp := Rat.div_mul_cancel (a:=x) (b:=d) (by grind)
  have rc := Rat.div_mul_cancel (a:=math.remainder) (b:=d) (by grind)
  have val : z=(q : Rat)+math.remainder/d := by dsimp [z]; grind
  have xlow : 0<x/d := (Rat.lt_div_iff dp).mpr (by grind)
  have xhigh : x/d<2 := (Rat.div_lt_iff dp).mpr xh
  have zl : 0<z := Rat.mul_pos kp xlow
  have zh : z<k*2 := Rat.mul_lt_mul_of_pos_left xhigh kp
  have small : -1<math.remainder/d := (Rat.lt_div_iff dp).mpr (by grind)
  have big : math.remainder/d<1 := (Rat.div_lt_iff dp).mpr (by grind)
  have qlow : 0≤q := by
    have ll : ((-1 : Int) : Rat)<(q : Rat) := by grind
    exact Int.le_of_lt_add_one (b:=q) (by have := Rat.intCast_lt_intCast.mp ll; omega)
  have qhigh : q<2^65 := by
    apply Rat.intCast_lt_intCast.mp
    simp only [Rat.intCast_pow,Rat.intCast_ofNat]; grind
  have unsigned : (((BitVec.ofInt 65 q).toNat : Nat) : Int)=q := by
    simp only [BitVec.toNat_ofInt]; omega
  have sr : math.remainder/d<0 ↔ r<0 := by
    rw [Rat.div_lt_iff dp,Rat.zero_mul,dec,Rat.div_lt_iff (by decide +kernel : (0 : Rat)<2^67),Rat.zero_mul]
    exact Rat.intCast_lt_intCast
  change (if (s.rows.pos-s.rows.neg).toInt<0 then _-1 else _) = z.floor
  rw [bits,canon,unsigned]
  split
  · rename_i h
    have hs := sr.mpr h
    apply Int.le_antisymm
    · apply Rat.le_floor_iff.mpr; simp only [Rat.intCast_sub,Rat.intCast_one]; grind
    · apply Int.le_of_lt_add_one; apply Rat.floor_lt_iff.mpr
      simp only [Int.sub_add_cancel]; grind
  · rename_i h
    have hs : ¬math.remainder/d<0 := fun e => h (sr.mp e)
    apply Int.le_antisymm
    · apply Rat.le_floor_iff.mpr; grind
    · apply Int.le_of_lt_add_one; apply Rat.floor_lt_iff.mpr
      simp only [Rat.intCast_add,Rat.intCast_one]; grind

end FormalArithmetic.Datapath.IntegerDivision
