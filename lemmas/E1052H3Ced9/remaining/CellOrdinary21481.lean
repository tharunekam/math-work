import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21481
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[707]? = some 21481 ∧
    ordinaryCells[707]? = some 0x1daeeb1ba003ed75b68f6ba03aebad7575d6baf7d683adb47d5ff5eaeedf7df5ebbbddef7d5d4076bedb5f56ed2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21481 0x1daeeb1ba003ed75b68f6ba03aebad7575d6baf7d683adb47d5ff5eaeedf7df5ebbbddef7d5d4076bedb5f56ed2f = true := by decide +kernel

theorem closed : (searchMode 21481 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21481
