import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13873
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[410]? = some 13873 ∧
    ordinaryCells[410]? = some 0xed7006eb7df7d5dafab7f5f5affbfeffb56dbb5d6f68eb68dd53d3dfb5ff56bb76efb5befebfb77bb7bdf568ed7db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13873 0xed7006eb7df7d5dafab7f5f5affbfeffb56dbb5d6f68eb68dd53d3dfb5ff56bb76efb5befebfb77bb7bdf568ed7db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 13873 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13873
