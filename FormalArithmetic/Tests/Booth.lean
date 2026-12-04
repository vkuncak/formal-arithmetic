import FormalArithmetic.Mul.Booth

open FormalArithmetic.Mul

example : (List.range 2).map (radix4Digit (0b1001 : BitVec 4)) = [1, -2] := by decide
example : (List.range 3).map (radix4Digit (0b001001 : BitVec 6)) = [1, -2, 1] := by decide
example : weightedDigits 2 (radix4Digit (0x80000000 : BitVec 32)) 16 = -2147483648 := by decide
example : weightedDigits 3 (radix8Digit (0xffffffff : BitVec 33)) 11 = 4294967295 := by decide
