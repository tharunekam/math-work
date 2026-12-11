import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6577
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[128]? = some 6577 ∧
    ordinaryCells[128]? = some 0x76b83b406f6b7df7d5dadbac6f5eb5ff7ab6df6d1d6d1bfebd5ddbefb7aeef77bdf568ed7db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6577 0x76b83b406f6b7df7d5dadbac6f5eb5ff7ab6df6d1d6d1bfebd5ddbefb7aeef77bdf568ed7db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 6577 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6577
