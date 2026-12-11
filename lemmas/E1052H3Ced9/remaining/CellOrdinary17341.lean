import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17341
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[539]? = some 17341 ∧
    ordinaryCells[539]? = some 0xed1ba03b683efb51befdad7d4007fdff575d5bf5ffff7fffd56dbb5efad1d6d1befdfbd7abbb075d00744dc7ed6fac1af7dd6edeafb7befbedea0dfbefb5bbd58ebbaffaf7df57bd6ddf7df5ebdbbc75da3feffbfea36b7bdef7bd777fab40768faf6fb6fb7ab5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17341 0xed1ba03b683efb51befdad7d4007fdff575d5bf5ffff7fffd56dbb5efad1d6d1befdfbd7abbb075d00744dc7ed6fac1af7dd6edeafb7befbedea0dfbefb5bbd58ebbaffaf7df57bd6ddf7df5ebdbbc75da3feffbfea36b7bdef7bd777fab40768faf6fb6fb7ab5b28 = true := by decide +kernel

theorem closed : (searchMode 17341 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17341
