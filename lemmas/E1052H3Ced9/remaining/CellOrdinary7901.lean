import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7901
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[175]? = some 7901 ∧
    ordinaryCells[175]? = some 0xf6f5f5803efabadbebad7fdab6dd6ed075bad8fafbedebbdbaf6aeba8eb68dbbdf5eafad7476d7bd7bd77af7deffb7d5dfdf77d5a3eb6f7ddbab5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7901 0xf6f5f5803efabadbebad7fdab6dd6ed075bad8fafbedebbdbaf6aeba8eb68dbbdf5eafad7476d7bd7bd77af7deffb7d5dfdf77d5a3eb6f7ddbab5b28 = true := by decide +kernel

theorem closed : (searchMode 7901 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7901
