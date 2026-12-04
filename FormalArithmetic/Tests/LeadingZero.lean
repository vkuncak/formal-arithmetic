import FormalArithmetic.Add.LeadingZero
import FormalArithmetic.Add.TrailingZero
import FormalArithmetic.Add.AlignedLZA
import FormalArithmetic.Add.UnorderedLZA

open FormalArithmetic.Add

private def checkCounter (depth : Nat) : Bool :=
  (List.range (2 ^ (2 ^ depth))).all fun n =>
    let (z, c) := leadingZeroTree depth (BitVec.ofNat (2 ^ depth) n)
    z == (n == 0) && (n == 0 || c.toNat + n.log2 + 1 == 2 ^ depth)

private def withinOne (pred actual : Nat) : Bool :=
  actual.log2 ≤ pred.log2 && pred.log2 ≤ actual.log2 + 1

private def checkPrediction {w : Nat} (x y : BitVec (w + 1)) : Bool := Id.run do
  let sum := x.toNat + y.toNat
  let limit := 2 ^ (w + 1)
  let ordered := (orderedSumPredictor x y).toNat
  let unordered := (unorderedSumPredictor x y).toNat
  let prop := (x ^^^ y).msb
  for cin in [false, true] do
    let tau := (trailingZeroPredictor x y cin).toNat
    for k in List.range (w + 2) do
      unless (tau % 2 ^ k == 0) == ((sum + cin.toNat) % 2 ^ k == 0) do return false
  if x.msb && !y.msb then
    let predicted := (alignedDifferencePredictor x y).toNat
    let diff := x.toNat - y.toNat
    unless (predicted == 0) == (diff == 1) do return false
    if predicted != 0 && !(predicted.log2 ≤ diff.log2 && diff.log2 ≤ predicted.log2 + 1) then return false
  if sum == limit && ordered != 1 then return false
  if sum > limit then
    let actual := sum - limit
    unless ordered ≥ 2 && withinOne ordered actual && withinOne ordered (actual + 1) do return false
  if sum + 1 == limit && unordered != 0 then return false
  if w > 0 && (sum == limit || sum + 2 == limit) && unordered != 1 then return false
  if prop && (sum > limit || sum + 2 < limit) then
    let actual := if sum > limit then sum - limit else limit - 2 - sum
    unless unordered ≥ 2 && withinOne unordered actual && withinOne unordered (actual + 1) do return false
  return true

private def checkWidth (w : Nat) : Bool :=
  let words := (List.range (2 ^ (w + 1))).map (BitVec.ofNat (w + 1))
  words.all fun x => words.all fun y => checkPrediction x y

#guard (List.range 4).all checkCounter
#guard (List.range 5).all checkWidth
#guard leadingZeroTree 6 (0x0000000000010000 : BitVec 64) == (false, 47)
#guard checkPrediction (0x80000012 : BitVec 32) 0x7ffffffc
#guard checkPrediction (0xffff000000000001 : BitVec 64) 0x123456789
#guard unorderedSumPredictor (12 : BitVec 4) 6 == 7
#guard unorderedSumPredictor (3 : BitVec 4) 9 == 7
