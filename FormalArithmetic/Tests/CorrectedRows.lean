import FormalArithmetic.Mul.CorrectedRows

open FormalArithmetic.Mul

private def carrySaveMatchesProduct : Bool :=
  (List.range 4).all fun x =>
    (List.range 16).all fun a =>
      (List.range 16).all fun b =>
        let digit := carrySaveDigit (BitVec.ofNat 4 a) (BitVec.ofNat 4 b)
        let rows := correctedUnsignedRows (BitVec.ofNat 2 x) digit 3
        rows.sum % 512 == x * (a + b) % 512

private def storedMatchesProduct : Bool :=
  (List.range 8).all fun x =>
    (List.range (staticLimit 2 + 1)).all fun y =>
      let packed := staticCodeWord (BitVec.ofNat 4 y) 2
      let digit := fun i => decodeStaticCode (packed.extractLsb' (2 * i) 2)
      let rows := correctedUnsignedRows (BitVec.ofNat 3 x) digit 2
      rows.sum % 256 == x * y % 256

#guard correctedUnsignedRows (5 : BitVec 3) (staticDigit (7 : BitVec 4)) 2 == [233, 58]
#guard carrySaveMatchesProduct
#guard storedMatchesProduct

private def radix8MatchesProduct : Bool :=
  (List.range 8).all fun x =>
    (List.range 32).all fun y =>
      let digit := radix8Digit (BitVec.ofNat 6 y)
      let rows := correctedRadix8Rows (BitVec.ofNat 3 x) digit 2
      rows.sum % 2048 == x * y % 2048

#guard correctedRadix8Rows (5 : BitVec 3) (radix8Digit (5 : BitVec 6)) 2 == [1833, 240]
#guard radix8MatchesProduct
