import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13309
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[384]? = some 13309 ∧
    ordinaryCells[384]? = some 0x1e03efabb5b1f563abd7ad7fdab6dda3affbdf56d1b7b7bd777bef7d5a37db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13309 0x1e03efabb5b1f563abd7ad7fdab6dda3affbdf56d1b7b7bd777bef7d5a37db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 13309 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13309
