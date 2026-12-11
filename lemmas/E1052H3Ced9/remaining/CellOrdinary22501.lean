import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22501
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[754]? = some 22501 ∧
    ordinaryCells[754]? = some 0x1eb77401df576f6aebeaddb7b7b56c07df576b6ebaeb5ff6adb768eb68dbdbadba03bdf5d6eeb777fd75efaffffbfffeab75d6ebaf777debaf6f7debbbdeb7b7dfbdf7fab406dfb6fab5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22501 0x1eb77401df576f6aebeaddb7b7b56c07df576b6ebaeb5ff6adb768eb68dbdbadba03bdf5d6eeb777fd75efaffffbfffeab75d6ebaf777debaf6f7debbbdeb7b7dfbdf7fab406dfb6fab5b2b = true := by decide +kernel

theorem closed : (searchMode 22501 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22501
