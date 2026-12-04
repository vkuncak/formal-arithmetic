import FormalArithmetic.Float.TininessThreshold
import FormalArithmetic.Float.InjectedTininess

open FormalArithmetic.Float

-- At p=4 and smallest normal 1/4, after-rounding tininess changes at 31/128.
#guard afterTinyFromMagnitude .nearestEven 4 (-2) (15 / 64)
#guard !(afterTinyFromMagnitude .nearestEven 4 (-2) (31 / 128))
#guard !(afterTinyFromMagnitude .nearestEven 4 (-2) (-31 / 128))
#guard afterTinyFromMagnitude .towardPositive 4 (-2) (-31 / 128)
#guard afterTinyFromMagnitude .towardPositive 4 (-2) (1 / 128)

-- With word units of 1/128 the smallest normal is encoded by magnitude 32.
private def nearestSum (magnitude : Nat) : Nat :=
  magnitude + tininessInjectionBias .nearestEven false 0

#guard tinyFromInjected .beforeRounding .nearestEven false 0 32 (nearestSum 31)
#guard !(tinyFromInjected .afterRounding .nearestEven false 0 32 (nearestSum 31))
#guard tinyFromInjected .afterRounding .nearestEven false 0 32 (nearestSum 30)
#guard !(tinyFromInjected .beforeRounding .nearestEven false 0 32 (nearestSum 32))
#guard !(tinyFromInjected .afterRounding .nearestEven false 0 32 (nearestSum 33))

-- The fixed-bias rounder consumes the same injected sum as the tininess test.
#guard roundFromInjected .nearestEven false 1 12 = (2, true)
#guard roundFromInjected .nearestEven false 1 16 = (4, true)
#guard roundFromInjected .nearestEven false 1 14 = (3, false)
