import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14221
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[423]? = some 14221 ∧
    ordinaryCells[423]? = some 0xf001bd6dfbbf7d5d7eefd7f50076b803b68dfab76ef57d41d6dbaebb68faebed1bb5daebb5800eae83ae8fabf5ff7fd756ebd7d5da0ef5b476babdbdebbbddef7d5a37db6b5b33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14221 0xf001bd6dfbbf7d5d7eefd7f50076b803b68dfab76ef57d41d6dbaebb68faebed1bb5daebb5800eae83ae8fabf5ff7fd756ebd7d5da0ef5b476babdbdebbbddef7d5a37db6b5b33 = true := by decide +kernel

theorem closed : (searchMode 14221 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14221
