import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15649
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[478]? = some 15649 ∧
    ordinaryCells[478]? = some 0x1e003aeb7d5aed75a3ed75b07fdff55faeadf5f576800360f5b6c1d6ff5d6d1d6bdbdebbbddef7d5a37db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15649 0x1e003aeb7d5aed75a3ed75b07fdff55faeadf5f576800360f5b6c1d6ff5d6d1d6bdbdebbbddef7d5a37db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 15649 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15649
