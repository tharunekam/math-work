import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7541
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[166]? = some 7541 ∧
    ordinaryCells[166]? = some 0x1e03feffabed6d375375ffff6adbed76d1d6d1babdbdebbbddef7d5a37db6b5b33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7541 0x1e03feffabed6d375375ffff6adbed76d1d6d1babdbdebbbddef7d5a37db6b5b33 = true := by decide +kernel

theorem closed : (searchMode 7541 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7541
