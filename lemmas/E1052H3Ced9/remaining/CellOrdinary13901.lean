import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13901
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[412]? = some 13901 ∧
    ordinaryCells[412]? = some 0xf001fba83eaf57f7fb680efbaeb6fd7d5b6ed1d6d1b7b7bd777bef7d5d4757b7d5d1bedb5f56ed27 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13901 0xf001fba83eaf57f7fb680efbaeb6fd7d5b6ed1d6d1b7b7bd777bef7d5d4757b7d5d1bedb5f56ed27 = true := by decide +kernel

theorem closed : (searchMode 13901 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13901
