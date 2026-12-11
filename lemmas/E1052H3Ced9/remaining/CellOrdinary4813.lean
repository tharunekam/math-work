import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4813
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[66]? = some 4813 ∧
    ordinaryCells[66]? = some 0xdc000751ba3bd1efbed1f7d5f6d6ea0318dd1baeaffb56eb768eeff5ff6baed751b7b7bd777bef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4813 0xdc000751ba3bd1efbed1f7d5f6d6ea0318dd1baeaffb56eb768eeff5ff6baed751b7b7bd777bef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 4813 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4813
