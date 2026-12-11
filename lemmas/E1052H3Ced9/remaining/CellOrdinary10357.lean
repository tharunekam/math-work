import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10357
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[266]? = some 10357 ∧
    ordinaryCells[266]? = some 0x1ffdadfff6b6f5ebbd6003fb5daed6fd1b6faeadb1da03ada369eef7a3b6f5ef5debdfdef7fd8efefbfedff7ab41e83ffefffab58feaed6fbbebab5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10357 0x1ffdadfff6b6f5ebbd6003fb5daed6fd1b6faeadb1da03ada369eef7a3b6f5ef5debdfdef7fd8efefbfedff7ab41e83ffefffab58feaed6fbbebab5b29 = true := by decide +kernel

theorem closed : (searchMode 10357 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10357
