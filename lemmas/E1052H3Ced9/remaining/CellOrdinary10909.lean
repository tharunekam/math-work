import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10909
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[286]? = some 10909 ∧
    ordinaryCells[286]? = some 0x783af5eb7f7b5f4007db46bed0075ddadeb1dafa375f6d7ed47e8ff7fd757abadda3bd7404f7fd7fdff5d5f57a8dbdbdebbbdf7bead007a3bea36df7eb56d8df6dad7d5f6d35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10909 0x783af5eb7f7b5f4007db46bed0075ddadeb1dafa375f6d7ed47e8ff7fd757abadda3bd7404f7fd7fdff5d5f57a8dbdbdebbbdf7bead007a3bea36df7eb56d8df6dad7d5f6d35 = true := by decide +kernel

theorem closed : (searchMode 10909 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10909
