import FormalArithmetic.SRT.Root4

open FormalArithmetic.SRT

-- Figure 10.4 starred cells and their ordinary values at the next iteration.
#guard (root4Threshold 8 0 0, root4Threshold 8 1 0) == (-80,-96)
#guard (root4Threshold 0 1 0, root4Threshold 0 2 0) == (-44,-48)
#guard (root4Threshold 1 2 3, root4Threshold 1 3 3) == (60,52)
#guard (root4Digit 1 2 59, root4Digit 1 2 60) == (1,2)

-- Exact squares, the exceptional row-one prefix, and a late digit near the upper endpoint.
#guard (root4 (1/4) 8).value == 1/2
#guard (root4 (9/16) 6).remainder == 0
#guard (List.range 3).map (fun j => (root4 (351/1024) (j+1)).value) == [1/2,9/16,37/64]
#guard (root4 (1023/1024) 6).value == 2047/2048
