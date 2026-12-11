import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7589
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[168]? = some 7589 ∧
    ordinaryCells[168]? = some 0x1e03bdf7df576beadfd7d6bfeffbfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7589 0x1e03bdf7df576beadfd7d6bfeffbfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 7589 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7589
