import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20849
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[682]? = some 20849 ∧
    ordinaryCells[682]? = some 0xf01fdaeb7d5faeafabadda0ffffbfeffffaffffbabadf51b7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20849 0xf01fdaeb7d5faeafabadda0ffffbfeffffaffffbabadf51b7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 20849 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20849
