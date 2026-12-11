import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14461
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[430]? = some 14461 ∧
    ordinaryCells[430]? = some 0x1b8fa0000020498ffffa8f7d7fdbb5f7d5f7d5daeb1301bebeb5f6f7d7fdab6fb5db475b46ed5ddbdebbbddef7d5a3b63afb6d6beaed2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14461 0x1b8fa0000020498ffffa8f7d7fdbb5f7d5f7d5daeb1301bebeb5f6f7d7fdab6fb5db475b46ed5ddbdebbbddef7d5a3b63afb6d6beaed2b = true := by decide +kernel

theorem closed : (searchMode 14461 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14461
