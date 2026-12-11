import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17489
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[544]? = some 17489 ∧
    ordinaryCells[544]? = some 0x3bfdba0fbfa37b01bb46eddbabaddf7beaebef51fd7ff56bbb5ebf7eab7ac01d7befb5d6dfaffbd5b63b4075b46d3ddbde80038fa8ebadf5f6b5f7df6baed7d44ddeaebdeb8fae8f5f7d5aed626dd6efeff6f7fd8ff7dff6ffbd5a0f5d7ddbebab5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17489 0x3bfdba0fbfa37b01bb46eddbabaddf7beaebef51fd7ff56bbb5ebf7eab7ac01d7befb5d6dfaffbd5b63b4075b46d3ddbde80038fa8ebadf5f6b5f7df6baed7d44ddeaebdeb8fae8f5f7d5aed626dd6efeff6f7fd8ff7dff6ffbd5a0f5d7ddbebab5b2c = true := by decide +kernel

theorem closed : (searchMode 17489 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17489
