import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6521
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[126]? = some 6521 ∧
    ordinaryCells[126]? = some 0xf1f407df576b6fbd77dd6bfed5b7daeda3ada375776f7aeef77bdf568ec6fb6d6beaed2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6521 0xf1f407df576b6fbd77dd6bfed5b7daeda3ada375776f7aeef77bdf568ec6fb6d6beaed2b = true := by decide +kernel

theorem closed : (searchMode 6521 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6521
