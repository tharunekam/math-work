import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11437
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[306]? = some 11437 ∧
    ordinaryCells[306]? = some 0x7ffbffd5effbffeff57bebd7adbd600fbeaed6df5d6bab6c76827537b475b46d37b5eef7a3da37afbed7bd77df6bdfdef7fd8eb6fefbfedff7ab41e83d07adbb6b7ddbab5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11437 0x7ffbffd5effbffeff57bebd7adbd600fbeaed6df5d6bab6c76827537b475b46d37b5eef7a3da37afbed7bd77df6bdfdef7fd8eb6fefbfedff7ab41e83d07adbb6b7ddbab5b28 = true := by decide +kernel

theorem closed : (searchMode 11437 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11437
