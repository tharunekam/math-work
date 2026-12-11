import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21001
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[688]? = some 21001 ∧
    ordinaryCells[688]? = some 0x7800faed6df5deaf8efd757d5f77d476baebbb5ff575a00db80dd75aef5b6ffbeffbeffbabaed7d5da0fb5bfef568fab7b7bd777bef7d5a37db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21001 0x7800faed6df5deaf8efd757d5f77d476baebbb5ff575a00db80dd75aef5b6ffbeffbeffbabaed7d5da0fb5bfef568fab7b7bd777bef7d5a37db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 21001 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21001
