import FormalArithmetic.Word.BitVectors
import FormalArithmetic.Word.Logical

open FormalArithmetic.Word

example : (intSlice (-1) 13 5).toNat = 31 := by decide +kernel
example : (intAnd (-16) (-11)) = -16 := by decide +kernel
example : (intXor (-1) 2) = -3 := by decide +kernel
example : signedFixed (1 : BitVec 1) (-2) = -(1 / 8 : Rat) := by decide +kernel
example : unsignedFixed (3 : BitVec 2) 6 = 48 := by decide +kernel
