import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21569
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[713]? = some 21569 ∧
    ordinaryCells[713]? = some 0x3c01dfbfabac68fd7ffda8df5f57683a0ff6eadea3b5bdbdebbbddef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21569 0x3c01dfbfabac68fd7ffda8df5f57683a0ff6eadea3b5bdbdebbbddef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 21569 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21569
