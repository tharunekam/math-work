import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17729
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[553]? = some 17729 ∧
    ordinaryCells[553]? = some 0x3c01f6baeb6ebaf476bed683b56ead6daeadb768ebad1b7b7bd777bef7d5a37db6b5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17729 0x3c01f6baeb6ebaf476bed683b56ead6daeadb768ebad1b7b7bd777bef7d5a37db6b5b32 = true := by decide +kernel

theorem closed : (searchMode 17729 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17729
