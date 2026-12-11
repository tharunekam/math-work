import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24953
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[846]? = some 24953 ∧
    ordinaryCells[846]? = some 0x7803ebadf7df576beadfd7d6bfeffbfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24953 0x7803ebadf7df576beadfd7d6bfeffbfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 24953 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24953
