import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12829
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[366]? = some 12829 ∧
    ordinaryCells[366]? = some 0x75c7d0006efbdff51bbbf6fbd5ac10ceebfffeffffaadf7fd5eb803d1f6ee7db5bbebfffeaeddf7add5dadddbeaedb41dada3b6bb5776eedebbbddef7d5a3b1dafb6d6beaed2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12829 0x75c7d0006efbdff51bbbf6fbd5ac10ceebfffeffffaadf7fd5eb803d1f6ee7db5bbebfffeaeddf7add5dadddbeaedb41dada3b6bb5776eedebbbddef7d5a3b1dafb6d6beaed2f = true := by decide +kernel

theorem closed : (searchMode 12829 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12829
