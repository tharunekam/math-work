import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12697
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[360]? = some 12697 ∧
    ordinaryCells[360]? = some 0x1e000eb1d6ed75afbea3b5f7d6bd5fd7d6803bd5b1ed1ff47fd75badfd7fdab75d7b5db47fdffff5dd7475d7afd7faffbfffebb5f57a8dd5ddbdebbbddef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12697 0x1e000eb1d6ed75afbea3b5f7d6bd5fd7d6803bd5b1ed1ff47fd75badfd7fdab75d7b5db47fdffff5dd7475d7afd7faffbfffebb5f57a8dd5ddbdebbbddef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 12697 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12697
