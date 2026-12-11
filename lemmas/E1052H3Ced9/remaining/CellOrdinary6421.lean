import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6421
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[122]? = some 6421 ∧
    ordinaryCells[122]? = some 0x1e00fbea3af5debed7db5b1edbb6dd5ff6adb768ebad1b7b7bd777bef7d5a0df6dad76bed2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6421 0x1e00fbea3af5debed7db5b1edbb6dd5ff6adb768ebad1b7b7bd777bef7d5a0df6dad76bed2e = true := by decide +kernel

theorem closed : (searchMode 6421 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6421
