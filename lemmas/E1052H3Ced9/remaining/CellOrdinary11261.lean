import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11261
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[300]? = some 11261 ∧
    ordinaryCells[300]? = some 0x7bdafb5800000eba836b76ed1db77bbea0debefb47df576b7507dbb6bfed5bac75da03bbfd7fdaebb5d46d9edf5d5eedff683bd6ddedd07bb6faebaf7af7bbdb7fdbec7beef7d5a376bdafb5fedbab5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11261 0x7bdafb5800000eba836b76ed1db77bbea0debefb47df576b7507dbb6bfed5bac75da03bbfd7fdaebb5d46d9edf5d5eedff683bd6ddedd07bb6faebaf7af7bbdb7fdbec7beef7d5a376bdafb5fedbab5b2d = true := by decide +kernel

theorem closed : (searchMode 11261 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11261
