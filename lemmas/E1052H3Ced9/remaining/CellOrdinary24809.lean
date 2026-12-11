import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24809
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[842]? = some 24809 ∧
    ordinaryCells[842]? = some 0xf7af5deb007fdff577beadb0753aebfffeffffaadb1da0ef3daffa8eb68db9ed6f7de8eb1ed6debdebbd7bef7fd8efefbfedff7ab47d1eb7ddbab5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24809 0xf7af5deb007fdff577beadb0753aebfffeffffaadb1da0ef3daffa8eb68db9ed6f7de8eb1ed6debdebbd7bef7fd8efefbfedff7ab47d1eb7ddbab5b2d = true := by decide +kernel

theorem closed : (searchMode 24809 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24809
