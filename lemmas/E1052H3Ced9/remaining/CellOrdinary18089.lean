import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18089
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[568]? = some 18089 ∧
    ordinaryCells[568]? = some 0x3f7ea0ea9bf6bb5ebd77ac01f6badbf5d5b63b4075b46d3ddef47d6f5eed6def5dd6ebdadbdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18089 0x3f7ea0ea9bf6bb5ebd77ac01f6badbf5d5b63b4075b46d3ddef47d6f5eed6def5dd6ebdadbdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b28 = true := by decide +kernel

theorem closed : (searchMode 18089 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18089
