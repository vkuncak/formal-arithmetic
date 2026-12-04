import FormalArithmetic.Mul.SignedCorrectedRows

open FormalArithmetic.Mul

private def signedRowsMatch (w n : Nat) : Bool :=
  (List.range (2 ^ (w + 1))).all fun x =>
    (List.range (2 ^ (2 * (n + 1)))).all fun y =>
      let xword := BitVec.ofNat (w + 1) x
      let yword := BitVec.ofNat (2 * (n + 1)) y
      let width := w + 1 + 2 * (n + 1)
      BitVec.ofNat width (correctedSignedRows xword (radix4Digit yword) n).sum ==
        BitVec.ofInt width (xword.toInt * yword.toInt)

#guard (List.range 5).all fun w => (List.range 3).all (signedRowsMatch w)
#guard correctedSignedRows (0b1011 : BitVec 4) (radix4Digit (2 : BitVec 4)) 1 == [16, 173, 57]
