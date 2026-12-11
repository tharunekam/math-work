import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12269
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[338]? = some 12269 ∧
    ordinaryCells[338]? = some 0x7addd0075dd6fafeaeaedef6affad6c01efbed7513d7fabbafab07bfdb57affbfeeadb768fb5b46deded7fdff56ed77b7bfb6ef7debbbdef6fbf7beff5680ddfb6fab5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12269 0x7addd0075dd6fafeaeaedef6affad6c01efbed7513d7fabbafab07bfdb57affbfeeadb768fb5b46deded7fdff56ed77b7bfb6ef7debbbdef6fbf7beff5680ddfb6fab5b2c = true := by decide +kernel

theorem closed : (searchMode 12269 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12269
