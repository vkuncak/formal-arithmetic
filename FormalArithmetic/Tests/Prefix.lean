import FormalArithmetic.Add.ParallelPrefix

open FormalArithmetic.Add

private def outputMatchesNat {w : Nat} (total : Nat) (result : BitVec w × Bool) : Bool :=
  result.1.toNat == total % 2 ^ w && result.2.toNat == total / 2 ^ w

private def lookaheadMatchesNat (w : Nat) : Bool :=
  let operands := List.range (2 ^ w)
  operands.all fun x => operands.all fun y => [false, true].all fun cin =>
    outputMatchesNat (x + y + cin.toNat) (addLookahead (BitVec.ofNat w x) (BitVec.ofNat w y) cin)

private def prefixesMatchNat (d x y : Nat) (cin : Bool) : Bool :=
  let xword := BitVec.ofNat (2 ^ d) x
  let yword := BitVec.ofNat (2 ^ d) y
  let expected := xword.toNat + yword.toNat + cin.toNat
  [addLadnerFischer d xword yword cin, addKoggeStone d xword yword cin,
    addBrentKung d xword yword cin].all (outputMatchesNat expected) &&
  (List.range (d + 1)).all fun k => outputMatchesNat expected (addHanCarlson k d xword yword cin)

private def prefixesMatchNatExhaustive (d : Nat) : Bool :=
  let operands := List.range (2 ^ (2 ^ d))
  operands.all fun x => operands.all fun y => [false, true].all (prefixesMatchNat d x y)

#guard (List.range 5).all lookaheadMatchesNat
#guard (List.range 3).all prefixesMatchNatExhaustive
#guard prefixesMatchNat 3 0xa7 0x39 true
#guard prefixesMatchNat 4 0x6a2e 0xdd97 false
#guard prefixesMatchNat 5 0xffffffff 0 true
#guard prefixesMatchNat 6 0xffffffffffffffff 1 false
