import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5009
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[75]? = some 5009 ∧
    ordinaryCells[75]? = some 0xf007daebb6b76d1daeaf41d1d76bb776bab6dda3ebfead1b7b7bd777bef7d5a37db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5009 0xf007daebb6b76d1daeaf41d1d76bb776bab6dda3ebfead1b7b7bd777bef7d5a37db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 5009 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5009
