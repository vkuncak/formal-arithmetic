import FormalArithmetic.Div.SingleCorrect
import FormalArithmetic.Div.DoubleCorrect

open FormalArithmetic.Div
open FormalArithmetic.Float

-- Product rounding would give 5/4 and erase the residual.
#guard fusedMulAdd .nearestEven 4 (9/8) (9/8) (-5/4) == 1/64

-- Both normalized operands are exact, while their quotient 6/5 is not.
#guard divsp (3/2) (5/4) .nearestEven == 10066330/8388608
#guard divsp (3/2) (5/4) .towardZero == 10066329/8388608
#guard divdp (3/2) (5/4) .nearestEven == 5404319552844595/4503599627370496
#guard divdp (3/2) (5/4) .towardPositive == 5404319552844596/4503599627370496
