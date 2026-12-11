import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16481
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[509]? = some 16481 ∧
    ordinaryCells[509]? = some 0x1e03efabadbed68d5adb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16481 0x1e03efabadbed68d5adb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 16481 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16481
