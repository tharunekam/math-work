import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16889
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[521]? = some 16889 ∧
    ordinaryCells[521]? = some 0x637fd5d7ff575ddaf5fbf56f5800dfeffabbdf577d7beaeac6034fab75d0076d4dd7fffdffff55b63b4076bad1b4f76f7a3e8f6bd6bb6d76bdebbdb5d7aefeff6f7fd8ff7dff6ffbd5a0f5d7ddbebab5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16889 0x637fd5d7ff575ddaf5fbf56f5800dfeffabbdf577d7beaeac6034fab75d0076d4dd7fffdffff55b63b4076bad1b4f76f7a3e8f6bd6bb6d76bdebbdb5d7aefeff6f7fd8ff7dff6ffbd5a0f5d7ddbebab5b32 = true := by decide +kernel

theorem closed : (searchMode 16889 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16889
