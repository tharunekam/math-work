import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6221
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[113]? = some 6221 ∧
    ordinaryCells[113]? = some 0x3debd77ac01fdaeb6fd756d8ed0701badfb5ed7fd475b46dfb5ed6f7de8eb1ed6debdebbd7bef7fd8efefbfedff7ab47d1eb7ddbab5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6221 0x3debd77ac01fdaeb6fd756d8ed0701badfb5ed7fd475b46dfb5ed6f7de8eb1ed6debdebbd7bef7fd8efefbfedff7ab47d1eb7ddbab5b28 = true := by decide +kernel

theorem closed : (searchMode 6221 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6221
