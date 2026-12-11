import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19309
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[618]? = some 19309 ∧
    ordinaryCells[618]? = some 0xf7bb5f6b0007da3ad8fd756d83abd7d5dfd5ba3aeefad01d75a31de7b7dfebfedd40775f57fdbd777add7fda03aeed600f6b46eddeebb78f6dddf5ebeef6f7b7b75ff6fb1df57d6bbeedff6efab41f6d7680306f5d401f41f5fd5bdf5b58f75fafdf5bab5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19309 0xf7bb5f6b0007da3ad8fd756d83abd7d5dfd5ba3aeefad01d75a31de7b7dfebfedd40775f57fdbd777add7fda03aeed600f6b46eddeebb78f6dddf5ebeef6f7b7b75ff6fb1df57d6bbeedff6efab41f6d7680306f5d401f41f5fd5bdf5b58f75fafdf5bab5b29 = true := by decide +kernel

theorem closed : (searchMode 19309 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19309
