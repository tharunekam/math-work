import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8933
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[216]? = some 8933 ∧
    ordinaryCells[216]? = some 0xed700001ba3ed75ba83f5d5aeb1daedddeb4013e809effabaf6d75189def8f7d5d471c0775dbab6fbf7ef5dfedd5ddbb6ee376b777d7af6ef77bdf57501dafb6d7d5aed2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8933 0xed700001ba3ed75ba83f5d5aeb1daedddeb4013e809effabaf6d75189def8f7d5d471c0775dbab6fbf7ef5dfedd5ddbb6ee376b777d7af6ef77bdf57501dafb6d7d5aed2b = true := by decide +kernel

theorem closed : (searchMode 8933 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8933
