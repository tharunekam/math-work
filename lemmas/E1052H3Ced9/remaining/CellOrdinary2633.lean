import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary2633
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[0]? = some 2633 ∧
    ordinaryCells[0]? = some 0xf0001d7d5befbea003b5777b6fdfeffffaad07db6bbebed41dda37beafb7576ed7d5803fb5f6b5ff7fdff6ac6ffabb683ed7db5a0dbdbdebbbddef7d5a0df6dad07b7afed5ffadafbeed37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 2633 0xf0001d7d5befbea003b5777b6fdfeffffaad07db6bbebed41dda37beafb7576ed7d5803fb5f6b5ff7fdff6ac6ffabb683ed7db5a0dbdbdebbbddef7d5a0df6dad07b7afed5ffadafbeed37 = true := by decide +kernel

theorem closed : (searchMode 2633 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary2633
