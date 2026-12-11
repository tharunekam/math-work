import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17417
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[543]? = some 17417 ∧
    ordinaryCells[543]? = some 0xfb75747fd7abd1d76bd7bb75fefbd7fbfeea3da3fafff56bbaf5fdd5bd6000ef576feaddddfea3d5dd7bdbef57560e80eb5d1d6d75affffbfffeab1f6ae0eaeb75bbbbf6adbfea3b401dadaeb46d3ddbde803a3af5ff57eaebdeb8ebd6eeb77f7fb7bfec7bf7dff6ffbd5a0f5d7ddbebab5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17417 0xfb75747fd7abd1d76bd7bb75fefbd7fbfeea3da3fafff56bbaf5fdd5bd6000ef576feaddddfea3d5dd7bdbef57560e80eb5d1d6d75affffbfffeab1f6ae0eaeb75bbbbf6adbfea3b401dadaeb46d3ddbde803a3af5ff57eaebdeb8ebd6eeb77f7fb7bfec7bf7dff6ffbd5a0f5d7ddbebab5b32 = true := by decide +kernel

theorem closed : (searchMode 17417 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17417
