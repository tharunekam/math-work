import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24109
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[818]? = some 24109 ∧
    ordinaryCells[818]? = some 0x780fbeaed6df5d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24109 0x780fbeaed6df5d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 24109 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24109
