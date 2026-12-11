import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12373
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[344]? = some 12373 ∧
    ordinaryCells[344]? = some 0x7800ffbfeaeedefabab0430dd7fffdffff55baf5f57683b5b476babdbdebbbddef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12373 0x7800ffbfeaeedefabab0430dd7fffdffff55baf5f57683b5b476babdbdebbbddef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 12373 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12373
