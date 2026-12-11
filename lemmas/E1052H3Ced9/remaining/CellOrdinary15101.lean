import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15101
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[455]? = some 15101 ∧
    ordinaryCells[455]? = some 0x3ed6c007daeb76d1faeaed7affa8ed7d5ed04dd5d01d6eada093d7dff5d58dbeedff68ebad8ed7bdebdeedff6efabdf77bead1f6bfedbab5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15101 0x3ed6c007daeb76d1faeaed7affa8ed7d5ed04dd5d01d6eada093d7dff5d58dbeedff68ebad8ed7bdebdeedff6efabdf77bead1f6bfedbab5b2a = true := by decide +kernel

theorem closed : (searchMode 15101 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15101
