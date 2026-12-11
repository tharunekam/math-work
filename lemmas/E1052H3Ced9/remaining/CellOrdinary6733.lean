import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6733
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[134]? = some 6733 ∧
    ordinaryCells[134]? = some 0x1f6bed600fb5d6ddf6b7aeadbeadd7d7df5a03ada37d5f5eedff6836df5eedf77af7bb7fdbbaf7ddefab477b5f5fedbab5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6733 0x1f6bed600fb5d6ddf6b7aeadbeadd7d7df5a03ada37d5f5eedff6836df5eedf77af7bb7fdbbaf7ddefab477b5f5fedbab5b31 = true := by decide +kernel

theorem closed : (searchMode 6733 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6733
