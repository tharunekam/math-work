import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5861
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[100]? = some 5861 ∧
    ordinaryCells[100]? = some 0x1ef5ebbd600fad7f7f576bac751dabaeb5d7bebab6c768eeac6f7bd47d6d1b7bab77abdf7a3adbd7af7aef5efbdff63bfbeffb7fdead07a376b7ddbab5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5861 0x1ef5ebbd600fad7f7f576bac751dabaeb5d7bebab6c768eeac6f7bd47d6d1b7bab77abdf7a3adbd7af7aef5efbdff63bfbeffb7fdead07a376b7ddbab5b2b = true := by decide +kernel

theorem closed : (searchMode 5861 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5861
