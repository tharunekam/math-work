import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10313
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[263]? = some 10313 ∧
    ordinaryCells[263]? = some 0x7803b6db6ebefbea3b5ebbd7dbedafa800fabd47e8c1dbabdefbea0dd1bafb575eb41f6edd5ff7fdff6a00dd769baeeffabad7db5f5768000003a003aed1d75fd57dada3ef56bdbdebbbddef7d5a37db6b5b35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10313 0x7803b6db6ebefbea3b5ebbd7dbedafa800fabd47e8c1dbabdefbea0dd1bafb575eb41f6edd5ff7fdff6a00dd769baeeffabad7db5f5768000003a003aed1d75fd57dada3ef56bdbdebbbddef7d5a37db6b5b35 = true := by decide +kernel

theorem closed : (searchMode 10313 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10313
