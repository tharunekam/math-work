import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15541
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[473]? = some 15541 ∧
    ordinaryCells[473]? = some 0x1e3e803feffa80ddaf47e8fb1f6ed77fbfeafb5b5f407d1f44ebd13d4ebed7affffb56eb768eb68dbdbdebbbdf7bead1c6fb6d6beaed2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15541 0x1e3e803feffa80ddaf47e8fb1f6ed77fbfeafb5b5f407d1f44ebd13d4ebed7affffb56eb768eb68dbdbdebbbdf7bead1c6fb6d6beaed2c = true := by decide +kernel

theorem closed : (searchMode 15541 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15541
