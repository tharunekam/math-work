import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20129
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[653]? = some 20129 ∧
    ordinaryCells[653]? = some 0x3c01f6baed7abaebd1d75bebab75bb47440eb076ffa027bfeffb56f51b7b7bd777bef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20129 0x3c01f6baed7abaebd1d75bebab75bb47440eb076ffa027bfeffb56f51b7b7bd777bef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 20129 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20129
