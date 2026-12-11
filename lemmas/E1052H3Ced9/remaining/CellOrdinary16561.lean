import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16561
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[512]? = some 16561 ∧
    ordinaryCells[512]? = some 0x1e00fbeaebefad6fd001b680fabad1f51f5d7af5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16561 0x1e00fbeaebefad6fd001b680fabad1f51f5d7af5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 16561 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16561
