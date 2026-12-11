import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9661
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[241]? = some 9661 ∧
    ordinaryCells[241]? = some 0x1e000027518f5faead7fdff576ffb747daeb7507ebab75bb4013dff5ff6baed751b7b7bd777bef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9661 0x1e000027518f5faead7fdff576ffb747daeb7507ebab75bb4013dff5ff6baed751b7b7bd777bef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 9661 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9661
