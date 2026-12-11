import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12553
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[351]? = some 12553 ∧
    ordinaryCells[351]? = some 0x76b80e8f7d5fdfd5dafb7beed6f5f5f5a03001be83d7d63aefafb7dbaef5fff6adb75dda3bd07aebdf5f6efb776ffaffb7fdbab68c7ac6eed7eb6a7d76bfead76edd60dd6b75befebfb77bb7bdf568ed7db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12553 0x76b80e8f7d5fdfd5dafb7beed6f5f5f5a03001be83d7d63aefafb7dbaef5fff6adb75dda3bd07aebdf5f6efb776ffaffb7fdbab68c7ac6eed7eb6a7d76bfead76edd60dd6b75befebfb77bb7bdf568ed7db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 12553 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12553
