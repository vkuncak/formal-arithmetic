import FormalArithmetic.Add.CircuitNetlist

open FormalArithmetic.Add

private def allCircuitAddersMatch (d x y : Nat) (carry : Bool) : Bool :=
  let xword := BitVec.ofNat (2 ^ d) x
  let yword := BitVec.ofNat (2 ^ d) y
  let expected := addCarry xword yword carry
  (Circuit.ripple (2 ^ d)).eval xword yword carry == expected &&
    (Circuit.lookahead (2 ^ d)).eval xword yword carry == expected &&
    (Circuit.ladnerFischer d).eval xword yword carry == expected &&
    (Circuit.koggeStone d).eval xword yword carry == expected &&
    (Circuit.brentKung d).eval xword yword carry == expected &&
    (List.range (d + 1)).all fun k => (Circuit.hanCarlson k d).eval xword yword carry == expected

#guard (List.range 3).all fun d =>
  let inputs := List.range (2 ^ (2 ^ d))
  inputs.all fun x => inputs.all fun y => [false, true].all (allCircuitAddersMatch d x y)

#guard (Circuit.ripple 0).eval 0 0 true == (0, true)
#guard (Circuit.lookahead 3).eval 0b101 0b011 false == (0b000, true)
#guard (Circuit.carrySave 4).eval 0b1101 0b1011 0b0100 == (0b0010, 0b1101)

private def inputValues {w : Nat} (x y z : BitVec w) (cin : Bool) : Circuit.Input → Bool
  | .x i => x.getLsbD i
  | .y i => y.getLsbD i
  | .z i => z.getLsbD i
  | .carry => cin

private def checkNetlist {w : Nat} (adder : Circuit.Adder w) : Bool :=
  let wires := adder.netlist
  let inputs := List.range (2 ^ w)
  inputs.all fun x => inputs.all fun y => [false, true].all fun cin =>
    let xword := BitVec.ofNat w x
    let yword := BitVec.ofNat w y
    let (sum, carry) := adder.eval xword yword cin
    wires.eval (inputValues xword yword 0 cin) == (List.range w).map sum.getLsbD ++ [carry]

#guard checkNetlist (Circuit.ripple 4)
#guard checkNetlist (Circuit.lookahead 4)
#guard checkNetlist (Circuit.ladnerFischer 2)
#guard checkNetlist (Circuit.koggeStone 2)
#guard checkNetlist (Circuit.brentKung 2)
#guard checkNetlist (Circuit.hanCarlson 1 2)

#guard (Circuit.carrySave 2).netlist.eval
  (inputValues (0b11 : BitVec 2) 0b10 0b01 false) == [false, false, true, true]
