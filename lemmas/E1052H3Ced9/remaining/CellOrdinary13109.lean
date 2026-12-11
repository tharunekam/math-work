import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13109
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[378]? = some 13109 ∧
    ordinaryCells[378]? = some 0x75dadee800edd1efabeefabad7fd41b5bdd1d5daed1fa0f6bb5ac1fa3f5ebdf7f5ffdffd57ab007bd68ef747ffea3bd407daef5a0f47aebadba00ed1da0ed1da9dfbff7feffdaffabad80fb5d6dfaeadb768eb68dbdbd77fdadf7bfb6ef7debbbdfb7dfbdf7fab40626d6dfb6fab5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13109 0x75dadee800edd1efabeefabad7fd41b5bdd1d5daed1fa0f6bb5ac1fa3f5ebdf7f5ffdffd57ab007bd68ef747ffea3bd407daef5a0f47aebadba00ed1da0ed1da9dfbff7feffdaffabad80fb5d6dfaeadb768eb68dbdbd77fdadf7bfb6ef7debbbdfb7dfbdf7fab40626d6dfb6fab5b2d = true := by decide +kernel

theorem closed : (searchMode 13109 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13109
