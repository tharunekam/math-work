import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9817
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[247]? = some 9817 ∧
    ordinaryCells[247]? = some 0x1e00fb5dda03b1d06dadd75ba8ebead7aeadd6ed1d6d1b7b7bd777bef7d5a37db6b5b34 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9817 0x1e00fb5dda03b1d06dadd75ba8ebead7aeadd6ed1d6d1b7b7bd777bef7d5a37db6b5b34 = true := by decide +kernel

theorem closed : (searchMode 9817 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9817
