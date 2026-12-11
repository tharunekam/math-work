import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17497
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[545]? = some 17497 ∧
    ordinaryCells[545]? = some 0x3c07df7dbeaf7fbfebfed5d5b3c7837abfeffaadb768ed6d1b7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17497 0x3c07df7dbeaf7fbfebfed5d5b3c7837abfeffaadb768ed6d1b7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 17497 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17497
