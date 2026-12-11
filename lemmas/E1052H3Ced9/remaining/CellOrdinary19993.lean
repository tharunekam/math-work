import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19993
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[647]? = some 19993 ∧
    ordinaryCells[647]? = some 0x780fbeaed6df5d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19993 0x780fbeaed6df5d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 19993 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19993
