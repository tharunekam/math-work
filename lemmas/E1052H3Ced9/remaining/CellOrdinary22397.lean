import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22397
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[749]? = some 22397 ∧
    ordinaryCells[749]? = some 0x1e00eb75bbbb1deb75f5d7c7d6df575f77beaf76faeed7dfeac1f6edaf77bdff7fdff7fdff7fdab6dda3ed6d1b7b7bd777bef7d5a37db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22397 0x1e00eb75bbbb1deb75f5d7c7d6df575f77beaf76faeed7dfeac1f6edaf77bdff7fdff7fdff7fdab6dda3ed6d1b7b7bd777bef7d5a37db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 22397 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22397
