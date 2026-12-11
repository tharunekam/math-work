import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16217
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[497]? = some 16217 ∧
    ordinaryCells[497]? = some 0x3c07df7df57df5d776beac7fafad7fdff7fdab6dda3ed6d1b7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16217 0x3c07df7df57df5d776beac7fafad7fdff7fdab6dda3ed6d1b7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 16217 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16217
