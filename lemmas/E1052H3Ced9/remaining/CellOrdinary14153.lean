import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14153
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[420]? = some 14153 ∧
    ordinaryCells[420]? = some 0x3c76d04936375b7bdef7ed47addef589b77bf6aedb7f7b40001dae8e83b5d1d7df51d68f5f6baed751d01d1d75d76bd7fdff5d5badda00fa9e8ff7fd7fdbaebded68dbdbdebbbdf7beaea3ab1bedb5f56ed31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14153 0x3c76d04936375b7bdef7ed47addef589b77bf6aedb7f7b40001dae8e83b5d1d7df51d68f5f6baed751d01d1d75d76bd7fdff5d5badda00fa9e8ff7fd7fdbaebded68dbdbdebbbdf7beaea3ab1bedb5f56ed31 = true := by decide +kernel

theorem closed : (searchMode 14153 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14153
