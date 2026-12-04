import FormalArithmetic.Mul.PartialProducts
import FormalArithmetic.Add.UnorderedLZA

open FormalArithmetic.Mul
open FormalArithmetic.Add

private def exhaustive4 (multiply : BitVec 4 → BitVec 4 → BitVec 8) : Bool :=
  (List.range 16).all fun x => (List.range 16).all fun y =>
    (multiply (BitVec.ofNat 4 x) (BitVec.ofNat 4 y)).toNat == x * y

#guard exhaustive4 multiplyUnsigned4
#guard exhaustive4 multiplyUnsigned8
#guard (multiplySigned4 (n := 4) 16 (0x80 : BitVec 8) (0x80 : BitVec 8)).toInt == 16384
#guard (multiplySigned4 (n := 4) 16 (0x80 : BitVec 8) (0x7f : BitVec 8)).toInt == -16256
#guard (multiplyCarrySave 8 2 (3 : BitVec 4) (15 : BitVec 4) 11).toNat == 78
#guard (multiplyStatic 8 (9 : BitVec 4) (staticCodeWord (7 : BitVec 4) 2)).toNat == 63
#guard (multiplyUnsigned8 (0xffffffff : BitVec 32) (0xffffffff : BitVec 32)).toNat == 0xfffffffe00000001
#guard unorderedSumPredictor (12 : BitVec 4) 6 == (7 : BitVec 3)
#guard unorderedSumPredictor (3 : BitVec 4) 9 == (7 : BitVec 3)
