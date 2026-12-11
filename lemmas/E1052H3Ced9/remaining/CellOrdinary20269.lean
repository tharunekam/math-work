import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20269
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[660]? = some 20269 ∧
    ordinaryCells[660]? = some 0x1ef6bed603ed75b75d6daeadb1bb4075b46c1dfb5bddbfed1f5bf76b6f7af7bb7fdbec7beef7d5a3ed75fedbab5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20269 0x1ef6bed603ed75b75d6daeadb1bb4075b46c1dfb5bddbfed1f5bf76b6f7af7bb7fdbec7beef7d5a3ed75fedbab5b2b = true := by decide +kernel

theorem closed : (searchMode 20269 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20269
