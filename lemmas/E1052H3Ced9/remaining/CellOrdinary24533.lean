import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24533
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[833]? = some 24533 ∧
    ordinaryCells[833]? = some 0x1e03bdf576b6003c7d5fdd637d7d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24533 0x1e03bdf576b6003c7d5fdd637d7d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b32 = true := by decide +kernel

theorem closed : (searchMode 24533 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24533
