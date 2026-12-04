import FormalArithmetic.SRT.PrescaledDivision
import FormalArithmetic.SRT.Division
import FormalArithmetic.SRT.Root8Run

open FormalArithmetic.SRT

#guard div4 (3/2) 1 4 == ⟨3/2,1/64,0⟩
#guard div8 (7/8) (3/4) 6 == ⟨38229/32768,1/32768,1/4⟩
#guard div4Digit (-13) == -2 && div4Digit (-12) == -1
#guard div8Threshold 0 7 == 113 && div8Threshold 1 0 == -114 &&
  div8Threshold 2 7 == 117 && div8Threshold 3 0 == -117
#guard root8 (1/4) 4 == ⟨1/2,1/4096,0⟩
#guard root8 (9/16) 6 == ⟨3/4,1/262144,0⟩
#guard root8 (1/2) 6 == ⟨46341/65536,1/262144,-4633/16384⟩
#guard root8 (1-1/65536) 4 == ⟨1,1/4096,-1/16⟩
#guard prescale4Bin 1 == 0 && prescale4Bin (7/4) == 6 && prescale4Bin (2-1/1024) == 7
#guard prescale4 (prescale4Bin (7/4))*(7/4) == 63/64
#guard (div4Prescaled (7/8) (7/4) 5).value == 1/2
