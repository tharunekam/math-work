import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15077
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[454]? = some 15077 ∧
    ordinaryCells[454]? = some 0x3ed6c07daeb6fd756dbadb7b476bd68eb68dbeedff6a76bdef5ef76ffb77df77bead1f6bfedbab5b27 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15077 0x3ed6c07daeb6fd756dbadb7b476bd68eb68dbeedff6a76bdef5ef76ffb77df77bead1f6bfedbab5b27 = true := by decide +kernel

theorem closed : (searchMode 15077 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15077
