import FormalArithmetic.Float.PrecisionRounding
import FormalArithmetic.Float.WordRounding
import FormalArithmetic.Float.OddRounding
import FormalArithmetic.Float.InjectedRounding

open FormalArithmetic.Float

-- A tie chooses its even endpoint, independent of the sign.
#guard roundGrid .nearestEven (1 / 2) (5 / 4) = ⟨1, true⟩
#guard roundGrid .nearestEven (1 / 2) (7 / 4) = ⟨2, true⟩
#guard roundGrid .nearestEven (1 / 2) (-5 / 4) = ⟨-1, true⟩
#guard roundGrid .nearestAway (1 / 2) (-5 / 4) = ⟨-3 / 2, true⟩
#guard roundGrid .towardPositive (1 / 2) (-5 / 4) = ⟨-1, true⟩
#guard roundGrid .towardNegative (1 / 2) (-5 / 4) = ⟨-3 / 2, true⟩
#guard roundGrid .toOdd (1 / 2) (5 / 4) = ⟨3 / 2, true⟩
#guard roundGrid .toOdd (1 / 2) (7 / 4) = ⟨3 / 2, true⟩
#guard roundGrid .toOdd (1 / 2) (-1) = ⟨-1, false⟩

#guard roundFixed .nearestEven false 15 2 = (4, true)
#guard roundFixed .towardNegative true 63 4 = (4, true)
#guard roundFixed .nearestEven false 255 0 = (255, false)
#guard roundFixed .nearestEven false (2 ^ 64 - 1) 1 = (2 ^ 63, true)

-- Overflow into the next binade is represented without a special case.
#guard roundPrecision .nearestEven 3 (15 / 8) = ⟨2, true⟩
#guard roundPrecision .nearestEven 3 (1 / 3) = ⟨5 / 16, true⟩

-- The same format rounds arbitrarily small values on the fixed grid.
#guard roundDenormal .nearestEven 4 (-2) (1 / 128) = ⟨0, true⟩
#guard roundDenormal .towardPositive 4 (-2) (1 / 128) = ⟨1 / 32, true⟩
#guard roundDenormal .nearestEven 4 (-2) (15 / 64) = ⟨1 / 4, true⟩
#guard underflows .beforeRounding .nearestEven 4 (-2) (31 / 128)
#guard !(underflows .afterRounding .nearestEven 4 (-2) (31 / 128))
#guard underflows .afterRounding .nearestEven 4 (-2) (15 / 64)
#guard !(underflows .beforeRounding .nearestEven 4 (-2) (7 / 32))

-- At 5/8 the direct result rounds up. Nearest at an intermediate precision creates
-- a midpoint and changes the final result, while the odd intermediate retains sticky.
#guard (roundFixed .nearestEven false (roundFixed .nearestEven false 5 1).1 2).1 = 0
#guard roundFixed .nearestEven false (roundFixed .toOdd false 5 1).1 2 =
  roundFixed .nearestEven false 5 3

-- The offset used at an even tie differs from the one used at an odd tie.
#guard roundFixedInjected .nearestEven false 10 2 = (2, true)
#guard roundFixedInjected .nearestEven false 14 2 = (4, true)
#guard roundFixedInjected .towardNegative true 12 2 = (3, false)
