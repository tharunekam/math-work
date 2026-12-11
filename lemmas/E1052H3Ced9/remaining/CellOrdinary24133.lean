import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24133
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[821]? = some 24133 ∧
    ordinaryCells[821]? = some 0x1e00fb5dd76bad8e37aeadb768ebad1b7b7bd777bef7d5a37db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24133 0x1e00fb5dd76bad8e37aeadb768ebad1b7b7bd777bef7d5a37db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 24133 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24133
