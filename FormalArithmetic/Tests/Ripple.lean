import FormalArithmetic.Add.Ripple

open FormalArithmetic.Add

-- The printed formula in Lemma 8.6 would give a carry on this input.
example : fullAdder false true false = (true, false) := rfl

example : addCarry (0 : BitVec 0) 0 false = (0, false) := rfl
example : addCarry (0 : BitVec 0) 0 true = (0, true) := rfl

private def smallWidthMatchesNat (w : Nat) : Bool :=
  let values := List.range (2 ^ w)
  values.all fun x =>
    values.all fun y =>
      [false, true].all fun cin =>
        let (sum, carry) := addCarry (BitVec.ofNat w x) (BitVec.ofNat w y) cin
        let exactSum := x + y + cin.toNat
        sum.toNat == exactSum % 2 ^ w && carry.toNat == exactSum / 2 ^ w

#guard (List.range 5).all smallWidthMatchesNat

#guard addCarry (0b1011 : BitVec 4) 0b0100 true == (0, true)
#guard addCarry (0xffffffff : BitVec 32) 0 true == (0, true)
#guard addCarry (0xffffffffffffffff : BitVec 64) 1 false == (0, true)
