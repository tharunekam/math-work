import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15737
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[480]? = some 15737 ∧
    ordinaryCells[480]? = some 0xfa83ea3a3bf8efeffaeb76eed7fd8318dddaffbfeffb7db5bf57ff7ff7ff6b7ffdfff7f6b6b6ed8310fb6b7db5b6f5f6bb5aebdb007471d47bd1d75b7a9d75baf7fdff7fd5db775f7beac78db68e8da6f7fdff7fd7fffdffff7fffdab6dda3ed6d1b7b1dd75db7abfbfdb7df7aeef1f5df6fef7dfead131b463a37df7d5b75fb6fab5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15737 0xfa83ea3a3bf8efeffaeb76eed7fd8318dddaffbfeffb7db5bf57ff7ff7ff6b7ffdfff7f6b6b6ed8310fb6b7db5b6f5f6bb5aebdb007471d47bd1d75b7a9d75baf7fdff7fd5db775f7beac78db68e8da6f7fdff7fd7fffdffff7fffdab6dda3ed6d1b7b1dd75db7abfbfdb7df7aeef1f5df6fef7dfead131b463a37df7d5b75fb6fab5b32 = true := by decide +kernel

theorem closed : (searchMode 15737 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15737
