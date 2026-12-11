import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23593
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[793]? = some 23593 ∧
    ordinaryCells[793]? = some 0x3c01f5db7df68ebabadf7d5dbafab0758debfeffbab6dda3ed6d1b7b7bd777bef7d5a37db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23593 0x3c01f5db7df68ebabadf7d5dbafab0758debfeffbab6dda3ed6d1b7b7bd777bef7d5a37db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 23593 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23593
