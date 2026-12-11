import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22777
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[762]? = some 22777 ∧
    ordinaryCells[762]? = some 0x3c7fa8f7d5fb4007df57db5b19b1b757fdab1bfeaeda0eb6836f6f7aeef77bdf57501bedb5f56ed27 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22777 0x3c7fa8f7d5fb4007df57db5b19b1b757fdab1bfeaeda0eb6836f6f7aeef77bdf57501bedb5f56ed27 = true := by decide +kernel

theorem closed : (searchMode 22777 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22777
