import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12289
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[341]? = some 12289 ∧
    ordinaryCells[341]? = some 0x7bd7aef5800ffad1377fdbfdff577beafab434ebaffffbfffeffffbfffeab6c7683ac481d01dbba9dd78ebbeaed7fd475b46d207477bdaefd76b7bef475bd6debdebbd7bef7fd8efefbfedff7ab41eabd1eb7ddbab5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12289 0x7bd7aef5800ffad1377fdbfdff577beafab434ebaffffbfffeffffbfffeab6c7683ac481d01dbba9dd78ebbeaed7fd475b46d207477bdaefd76b7bef475bd6debdebbd7bef7fd8efefbfedff7ab41eabd1eb7ddbab5b31 = true := by decide +kernel

theorem closed : (searchMode 12289 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12289
