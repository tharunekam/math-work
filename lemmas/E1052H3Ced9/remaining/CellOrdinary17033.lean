import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17033
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[527]? = some 17033 ∧
    ordinaryCells[527]? = some 0x1e00dddf7befafbd5f7bebababaff5fafb57fdff55d75bb401f46ed7aeaf63ebb5edd5edd5dadd1b7b7bd777bef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17033 0x1e00dddf7befafbd5f7bebababaff5fafb57fdff55d75bb401f46ed7aeaf63ebb5edd5edd5dadd1b7b7bd777bef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 17033 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17033
