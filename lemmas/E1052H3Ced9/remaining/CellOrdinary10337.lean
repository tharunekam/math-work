import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10337
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[265]? = some 10337 ∧
    ordinaryCells[265]? = some 0x1dffbffaba83aa718ee3b5db5b7df7d5aeb77407fd6bb4077beafbeaed7db5d6bad7bad7d75a37b476ba9effaffb51bad76beaed0001da3d5b4013d7507ad75efadaefd5d5d00741d475007ad7d6d7d5d5d6f55d6d1f56bd8eba3aebbb7eaf5ebedff5aedddbd7f6bdbdf7aeef75d77abaf6df7bdeef7fab406df6fb6fab5b35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10337 0x1dffbffaba83aa718ee3b5db5b7df7d5aeb77407fd6bb4077beafbeaed7db5d6bad7bad7d75a37b476ba9effaffb51bad76beaed0001da3d5b4013d7507ad75efadaefd5d5d00741d475007ad7d6d7d5d5d6f55d6d1f56bd8eba3aebbb7eaf5ebedff5aedddbd7f6bdbdf7aeef75d77abaf6df7bdeef7fab406df6fb6fab5b35 = true := by decide +kernel

theorem closed : (searchMode 10337 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10337
