import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15073
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[453]? = some 15073 ∧
    ordinaryCells[453]? = some 0x780f5d7daf41d1dae8c7f5d7fdff501bd7d75defabfedadf501b7b563d6d1fd7fff7fffd7fffdffff55bafb5db47fffdbbaffffb776bead1babdbdebbbddef7d5a37db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15073 0x780f5d7daf41d1dae8c7f5d7fdff501bd7d75defabfedadf501b7b563d6d1fd7fff7fffd7fffdffff55bafb5db47fffdbbaffffb776bead1babdbdebbbddef7d5a37db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 15073 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15073
