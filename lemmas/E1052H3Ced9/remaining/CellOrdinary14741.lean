import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14741
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[444]? = some 14741 ∧
    ordinaryCells[444]? = some 0xf1daed809f57a3d7adf57eff6fba03efabb5baebadafafad7fdabaeb7683add1b7b7bd777bef7d5d40744dde37b6b71b5b1bedb5f56ed31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14741 0xf1daed809f57a3d7adf57eff6fba03efabb5baebadafafad7fdabaeb7683add1b7b7bd777bef7d5d40744dde37b6b71b5b1bedb5f56ed31 = true := by decide +kernel

theorem closed : (searchMode 14741 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14741
