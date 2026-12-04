import FormalArithmetic.Float.PrecisionOdd

open FormalArithmetic.Float

private def modes : List RoundingMode :=
  [.towardZero, .awayFromZero, .nearestEven, .nearestAway, .toOdd, .towardPositive, .towardNegative]

private def agrees (x : Rat) (p k : Nat) : Bool :=
  let y := (roundPrecision .toOdd k x).value
  binaryExponent x == binaryExponent y && modes.all fun mode =>
    roundPrecision mode p y == roundPrecision mode p x

-- Tiny perturbations straddle the binade boundary and both signs of a midpoint.
#guard [0, 1/3, -1/3, 1, -1, 1-1/257, 1+1/257, 5/4, -5/4,
  5/4-1/1001, 5/4+1/1001, -(5/4-1/1001), -(5/4+1/1001)].all fun x =>
  (List.range 4).all fun i => agrees x (i+1) (i+3)
#guard agrees (1/3) 24 26 && agrees (-1/3) 53 55
-- With only one extra bit, a fine odd endpoint can be a *coarse* midpoint.
#guard (roundPrecision .nearestEven 2 (roundPrecision .toOdd 3 (4/3)).value).value == 1
#guard (roundPrecision .nearestEven 2 (4/3)).value == 3/2
