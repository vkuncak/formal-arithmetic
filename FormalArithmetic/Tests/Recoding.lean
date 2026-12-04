import FormalArithmetic.Mul.Recoding

open FormalArithmetic.Mul

private def carrySaveMatchesNat (n : Nat) : Bool :=
  let values := List.range (2 ^ (2 * n))
  values.all fun a => values.all fun b =>
    let digit := carrySaveDigit (BitVec.ofNat (2 * n) a) (BitVec.ofNat (2 * n) b)
    weightedDigits 2 digit (n + 1) == ((a : Int) + b) &&
      decide (0 ≤ digit n) &&
      (List.range (n + 1)).all fun i => decide (-2 ≤ digit i ∧ digit i ≤ 2)

private def packedCodesMatchNat (n : Nat) : Bool :=
  (List.range (staticLimit n + 1)).all fun value =>
    let word := BitVec.ofNat (2 * n) value
    let packed := staticCodeWord word n
    let digit := fun i => decodeStaticCode (packed.extractLsb' (2 * i) 2)
    weightedDigits 2 digit n == (value : Int) &&
      (n == 0 || decide (0 ≤ digit (n - 1))) &&
      (List.range n).all fun i => decide (-1 ≤ digit i ∧ digit i ≤ 2)

#guard (List.range 4).all carrySaveMatchesNat
#guard (List.range 5).all packedCodesMatchNat

#guard (List.range 3).map (carrySaveDigit (15 : BitVec 4) 11) == [-2, -1, 2]
#guard staticCodeWord (7 : BitVec 4) 2 == 0b1011
-- An incoming carry raises the middle chunk from 3 to 4.
#guard (List.range 3).map (staticDigit (15 : BitVec 6)) == [-1, 0, 1]
-- The extra top carry-save digit retains a carry beyond both 32-bit words.
#guard weightedDigits 2 (carrySaveDigit (0xffffffff : BitVec 32) 0xffffffff) 17 == 0x1fffffffe
