import FormalArithmetic.Add.CarrySave

open FormalArithmetic.Add

private def smallWidthMatchesNat (w : Nat) : Bool :=
  let values := List.range (2 ^ w)
  let columns := List.range w
  values.all fun x =>
    values.all fun y =>
      values.all fun z =>
        let (sum, carry) := compress3 (BitVec.ofNat w x) (BitVec.ofNat w y) (BitVec.ofNat w z)
        x + y + z == sum.toNat + 2 * carry.toNat &&
          columns.all fun i =>
            let weight := 2 ^ i
            let digitSum := x / weight % 2 + y / weight % 2 + z / weight % 2
            (sum.getLsbD i).toNat == digitSum % 2 && (carry.getLsbD i).toNat == digitSum / 2

#guard (List.range 5).all smallWidthMatchesNat

#guard compress3 (0b1101 : BitVec 4) 0b1011 0b0100 == (0b0010, 0b1101)
#guard compress3 (0x80000000 : BitVec 32) 0x80000000 0 == (0, 0x80000000)
#guard compress3 (0xffffffffffffffff : BitVec 64) 0xffffffffffffffff 0xffffffffffffffff ==
  (0xffffffffffffffff, 0xffffffffffffffff)
