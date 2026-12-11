import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16033
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[491]? = some 16033 ∧
    ordinaryCells[491]? = some 0x1e03ed75b7af5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16033 0x1e03ed75b7af5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 16033 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16033
