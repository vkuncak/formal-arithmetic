import FormalArithmetic.Datapath.DivisionNormalize

/-!
# Quotient alignment, underflow, and the power-of-two shortcut

Which bit of a quotient is its guard bit? The divider emits six binary
places per iterative clock, but their weights depend on the operand
exponents. Once the quotient is tiny, the representable spacing remains
fixed while the quotient's leading bit moves toward zero. Each exponent
step below the smallest normal moves one more computed bit into the
discarded tail. Selecting the destination grid before rounding preserves
which side of its midpoint the exact quotient falls on.

A divisor whose normalized significand is one has port value $2^{66}$.
The exact quotient significand then equals the dividend port in units
of $2^{-63}$. The bypass supplies this exact coefficient directly to
the same alignment and rounding tail (§18.4, Lemma 18.10).
-/

namespace FormalArithmetic.Datapath.Radix8
open FormalArithmetic.Float FormalArithmetic.ISA.Arm

private def fineResult (ports : DivisionPorts) (c : Nat) : Int × Bool :=
  if ports.divisor = BitVec.ofNat 71 (2^66) then
    coarsen ((ports.input.toNat : Int),true) (63-6*c)
  else
    outputAt (portBin ports.divisor) ports.input ports.divisor c

private theorem fineResult_correct (ports : DivisionPorts) (x d : Rat)
    (dl : 1/2≤d) (dh : d<1) (xl : 0<x) (xh : x<2*d)
    (divRep : d=(ports.divisor.toNat : Rat)/2^67) (inputRep : x/8=(ports.input.toNat : Rat)/2^67)
    (c : Nat) (lim : c≤9) :
    let z := 2^(6*c)*(x/d)
    fineResult ports c = (z.floor,decide (z=(z.floor : Rat))) := by
  unfold fineResult
  split
  · rename_i bypass
    have half : d=1/2 := by rw [divRep,bypass]; decide +kernel
    have rights : (6*c)+(63-6*c)=63 := by omega
    have pp := Rat.intCast_inj.mpr (Int.pow_add 2 (6*c) (63-6*c))
    simp only [rights,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat] at pp
    have positive := Rat.pow_pos (n := 63-6*c) (by decide : (0 : Rat)<2)
    have cancel := Rat.div_mul_cancel (a := (ports.input.toNat : Rat)) (b := 2^(63-6*c)) (by grind)
    have grid : (ports.input.toNat : Rat)/2^(63-6*c) = 2^(6*c)*(x/d) := by grind
    have h := coarsen_spec ((ports.input.toNat : Int) : Rat) (63-6*c)
    have gridInt : (((ports.input.toNat : Int) : Rat)/2^(63-6*c)) = 2^(6*c)*(x/d) := grid
    simpa [gridInt] using h
  · rw [portBin_correct _ d dl dh divRep]
    exact outputAt_correct x d _ _ dl dh xl xh divRep inputRep c lim

/-- **Source:** Russinoff §18.4, Lemmas 18.10–18.17.
**Definition:** Choose the power-of-two shortcut or paired-word feedback path and round at an explicitly selected exponent grid.
**Rationale:** The change from the actual quotient exponent to the minimum normal exponent determines all extra underflow shifts.
**Formalization:** The exponent of the final grid names the weight of a retained unit. -/
def roundPorts (mode : RoundingMode) (negative : Bool) (p : Nat) (ports : DivisionPorts)
    (grid : Int) : Rounded :=
  let c := (p+5)/6
  let drop := (grid - (ports.exponent+1-(6*c : Nat))).toNat
  roundGuarded mode negative (binaryScale grid) (coarsen (fineResult ports c) drop)

private theorem natScale (n : Nat) : binaryScale (n : Int) = (2 : Rat)^n := by
  simp [binaryScale,Rat.zpow_natCast]

/-- **Source:** Russinoff §18.4, Lemmas 18.10–18.17.
**Statement:** On every applicable normal or coarser subnormal grid, the aligned quotient words and inexact flag produce the same result as direct rounding.
**Proof:** Convert the shift count to an equality of binary scales, then use the certified fine output, coarsening theorem, and half-grid rounding theorem.
**Formalization:** Handles arbitrarily large shifts from tiny results and precisions through 54. -/
theorem roundPorts_correct (mode : RoundingMode) (negative : Bool) (p : Nat)
    (ports : DivisionPorts) (grid : Int) (x d : Rat)
    (dl : 1/2≤d) (dh : d<1) (xl : 0<x) (xh : x<2*d) (lim : p≤54)
    (divRep : d=(ports.divisor.toNat : Rat)/2^67) (inputRep : x/8=(ports.input.toNat : Rat)/2^67)
    (coarse : ports.exponent+1-(p : Int) ≤ grid) :
    let mag := (x/d)*binaryScale ports.exponent
    roundPorts mode negative p ports grid =
      roundGrid mode (binaryScale grid) (if negative then -mag else mag) := by
  let c := (p+5)/6
  let drop := (grid-(ports.exponent+1-(6*c : Nat))).toNat
  let mag := (x/d)*binaryScale ports.exponent
  have cwidth : p ≤ 6*c := by dsimp [c]; omega
  have drops : (drop : Int)+ports.exponent+1 = grid+((6*c : Nat) : Int) := by dsimp [drop]; omega
  have sc : (2 : Rat)^drop*binaryScale ports.exponent*2 = binaryScale grid*2^(6*c) := by
    rw [← natScale, ← natScale, ← binaryScale_add, show (2 : Rat)=binaryScale 1 by decide +kernel,
      ← binaryScale_add, drops,binaryScale_add]
  have gp := binaryScale_pos grid
  have ep := binaryScale_pos ports.exponent
  have dropPos := Rat.pow_pos (n:=drop) (by decide : (0 : Rat)<2)
  have cc := Rat.div_mul_cancel (a := 2^(6*c)*(x/d)) (b := 2^drop) (by grind)
  have gc := Rat.div_mul_cancel (a := mag) (b := binaryScale grid) (by grind)
  have posD : 0<d := by grind
  have mp : 0<mag := Rat.mul_pos ((Rat.lt_div_iff posD).mpr (by grind)) ep
  have gridEq : (2^(6*c)*(x/d))/2^drop = 2*(mag/binaryScale grid) := by dsimp [mag] at *; grind
  unfold roundPorts
  change roundGuarded _ _ _ (coarsen (fineResult ports c) drop) = _
  rw [fineResult_correct ports x d dl dh xl xh divRep inputRep c (by dsimp [c]; omega),coarsen_spec]
  change roundGuarded _ _ _ (((2^(6*c)*(x/d))/2^drop).floor,_) = _
  rw [gridEq]
  exact roundGuarded_correct mode negative _ mag gp mp

end FormalArithmetic.Datapath.Radix8
