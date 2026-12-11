import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13781
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[407]? = some 13781 ∧
    ordinaryCells[407]? = some 0xfb5b01f7d5dadd75dbadbabfed5d75baf6803add1b75eedff6bb7bdebdeedff6eebdf77bead1f6bfedbab5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13781 0xfb5b01f7d5dadd75dbadbabfed5d75baf6803add1b75eedff6bb7bdebdeedff6eebdf77bead1f6bfedbab5b2d = true := by decide +kernel

theorem closed : (searchMode 13781 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13781
