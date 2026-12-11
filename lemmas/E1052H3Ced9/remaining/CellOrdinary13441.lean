import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13441
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[389]? = some 13441 ∧
    ordinaryCells[389]? = some 0x3c7d0007f6afaba027fd6f7d47df576b60febeb5ff6add7afabb41d6d1daeaf6f7aeef77bdf568ec6fb6d6beaed2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13441 0x3c7d0007f6afaba027fd6f7d47df576b60febeb5ff6add7afabb41d6d1daeaf6f7aeef77bdf568ec6fb6d6beaed2e = true := by decide +kernel

theorem closed : (searchMode 13441 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13441
