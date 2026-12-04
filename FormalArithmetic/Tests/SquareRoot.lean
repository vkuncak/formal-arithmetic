import FormalArithmetic.Float.RootRounding

open FormalArithmetic.Float

private def checkSmall (a b n : Nat) : Bool :=
  let q := trialRoot a b n
  let target := a * 4 ^ n
  let bracket := q ^ 2 * b ≤ target && target < (q + 1) ^ 2 * b
  let u := oddRoot a b n
  bracket && (List.range (2 ^ n + 1)).all fun c =>
    compare (c ^ 2 * b) target == compare (2 * c) u

#guard (List.range 12).all fun a => (List.range (12 - a)).all fun gap =>
  (List.range 6).all fun n => checkSmall a (a + gap + 1) n
#guard trialRoot 1 2 4 == 11
#guard oddRoot 1 2 3 == 11
#guard oddRoot 1 4 3 == 8
#guard rootApprox 2 3 == 11/8
#guard rootApprox (1/8) 3 == 11/32
#guard rootApprox (9/25) 4 == 19/32

-- The exact square root at the 3-bit midpoint is 9/8.
private def rounded (mode : RoundingMode) (x : Rat) :=
  (roundPrecision mode 3 (rootApprox x 4)).value

#guard rounded .nearestEven (81/64) == 1
#guard rounded .nearestAway (81/64) == 5/4
#guard rounded .nearestEven (81/64 + 1/4096) == 5/4
#guard rounded .nearestEven (81/64 - 1/4096) == 1
#guard rounded .towardNegative (81/64) == 1
#guard rounded .towardPositive (81/64) == 5/4
#guard rootApprox 4 53 == 2
#guard rootApprox (1/64) 24 == 1/8
