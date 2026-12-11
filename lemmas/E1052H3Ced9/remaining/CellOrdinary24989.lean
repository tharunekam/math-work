import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24989
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[848]? = some 24989 ∧
    ordinaryCells[848]? = some 0xf007fdff577bead18861baffffbfffea8df5f57683b5b475bdbdebbbddef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24989 0xf007fdff577bead18861baffffbfffea8df5f57683b5b475bdbdebbbddef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 24989 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24989
