import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3797
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[35]? = some 3797 ∧
    ordinaryCells[35]? = some 0xdbbebb75f51fa83d63df57571ed7df5b7d6fa0effb51ea3babf7ddea3d475db5eeeeef5ef76ffb51f6bac01f6badbf5d5b758e8df5f6d1eddbd5da3ada37d5f5eedff6bd0775f77ddebdeedff6e37beef7d5affb475ed7d7fb6ead76bed28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3797 0xdbbebb75f51fa83d63df57571ed7df5b7d6fa0effb51ea3babf7ddea3d475db5eeeeef5ef76ffb51f6bac01f6badbf5d5b758e8df5f6d1eddbd5da3ada37d5f5eedff6bd0775f77ddebdeedff6e37beef7d5affb475ed7d7fb6ead76bed28 = true := by decide +kernel

theorem closed : (searchMode 3797 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3797
