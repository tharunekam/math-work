import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22769
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[761]? = some 22769 ∧
    ordinaryCells[761]? = some 0x3b6edbd7aef5803ed75b7ebab6ebda3b683075df57dadd0776eb6d7d6ebb68fa0eb6a1ebd7b68eb68ddabbf5beaeba0edd6dd75afadd76d07af6f6d7bbde83ab76ba0f7d6befabdaf6f5debdfdef7fd8eb77efbfedff7ab41dd1b68fab76baedb77ab7ddbab5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22769 0x3b6edbd7aef5803ed75b7ebab6ebda3b683075df57dadd0776eb6d7d6ebb68fa0eb6a1ebd7b68eb68ddabbf5beaeba0edd6dd75afadd76d07af6f6d7bbde83ab76ba0f7d6befabdaf6f5debdfdef7fd8eb77efbfedff7ab41dd1b68fab76baedb77ab7ddbab5b2e = true := by decide +kernel

theorem closed : (searchMode 22769 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22769
