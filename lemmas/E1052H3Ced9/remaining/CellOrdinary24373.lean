import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24373
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[829]? = some 24373 ∧
    ordinaryCells[829]? = some 0x7803ebadf7da9ebefabb75f577d683f5ff7fdd5daed7d5da03aebd7bfeffb56bed6d1f56bdbdebbbddef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24373 0x7803ebadf7da9ebefabb75f577d683f5ff7fdd5daed7d5da03aebd7bfeffb56bed6d1f56bdbdebbbddef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 24373 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24373
