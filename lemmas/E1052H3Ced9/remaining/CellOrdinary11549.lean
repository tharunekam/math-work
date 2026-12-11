import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11549
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[309]? = some 11549 ∧
    ordinaryCells[309]? = some 0x780fb5d63bebaf57aea3bafbeafabb401bfdff563add1ff56bdbdebbbddef7d5a37db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11549 0x780fb5d63bebaf57aea3bafbeafabb401bfdff563add1ff56bdbdebbbddef7d5a37db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 11549 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11549
