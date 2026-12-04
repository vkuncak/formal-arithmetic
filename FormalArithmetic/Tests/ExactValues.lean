import FormalArithmetic.Float.Normalization

open FormalArithmetic.Float

#guard ((-5 / 3 : Rat).floor, (-5 / 3 : Rat).ceil) == (-2, -1)
#guard floorRemainder (-5 / 3) (1 / 2) == (1 / 3)
#guard gridTruncate (-5 / 3) 2 == -7 / 4
#guard gridTruncate (-5 / 3) (-2) == -4
#guard gridTruncate 7 (-2) == 4

#guard (sign 0, binaryExponent 0, significand 0) == (0, 0, 0)
#guard (sign (-1 / 3), binaryExponent (-1 / 3), significand (-1 / 3)) == (-1, -2, 4 / 3)
#guard binaryExponent (binaryScale (-1022)) == -1022
#guard binaryExponent (binaryScale 1023) == 1023
#guard decide (precisionExact (7/4) 3) && !decide (precisionExact (7/4) 2)
#guard (previousPositive 1 3, nextPositive 1 3) == (7/8, 5/4)
#guard (previousPositive (7/4) 3, nextPositive (7/4) 3) == (3/2, 2)
#guard (previousPositive 1 1, nextPositive 1 1) == (1/2, 2)
#guard (previousPositive 1 53, nextPositive 1 53) == (1 - binaryScale (-53), 1 + binaryScale (-52))
