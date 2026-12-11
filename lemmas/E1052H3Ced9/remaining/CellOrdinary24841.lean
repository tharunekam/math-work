import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24841
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[844]? = some 24841 ∧
    ordinaryCells[844]? = some 0xf07abdabc4d37b5f5f7afed407df576b6f47d5afafad7fdab6dda3ada36f6f7aeef7defaba831bedb5f56ed2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24841 0xf07abdabc4d37b5f5f7afed407df576b6f47d5afafad7fdab6dda3ada36f6f7aeef7defaba831bedb5f56ed2c = true := by decide +kernel

theorem closed : (searchMode 24841 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24841
