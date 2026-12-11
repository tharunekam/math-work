import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19429
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[623]? = some 19429 ∧
    ordinaryCells[623]? = some 0x3c0006fbd6f7eefbbf7f51f6d7560eba3636eaffffbfffeab1bfeaeda0ebb5a0dbdbdebbbddef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19429 0x3c0006fbd6f7eefbbf7f51f6d7560eba3636eaffffbfffeab1bfeaeda0ebb5a0dbdbdebbbddef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 19429 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19429
