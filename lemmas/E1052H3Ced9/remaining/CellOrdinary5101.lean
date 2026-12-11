import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5101
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[79]? = some 5101 ∧
    ordinaryCells[79]? = some 0xdc0001d7addda3efa80faedadf7df51d1b6fab76bb5ddafa89f5d7d5d5f5a0eebad7fdff7fdabebebeb7d5d6bb5f6eefd5db4001d5fd57dada3eaeaeedef5ddeef7bead1d7db6b5b35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5101 0xdc0001d7addda3efa80faedadf7df51d1b6fab76bb5ddafa89f5d7d5d5f5a0eebad7fdff7fdabebebeb7d5d6bb5f6eefd5db4001d5fd57dada3eaeaeedef5ddeef7bead1d7db6b5b35 = true := by decide +kernel

theorem closed : (searchMode 5101 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5101
