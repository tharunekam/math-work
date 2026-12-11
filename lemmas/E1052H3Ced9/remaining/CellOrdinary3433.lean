import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3433
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[26]? = some 3433 ∧
    ordinaryCells[26]? = some 0x76b803efabac63f5ff6a37d76f7d5db41d6d1d76aeedef5ddeef7bead1d7db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3433 0x76b803efabac63f5ff6a37d76f7d5db41d6d1d76aeedef5ddeef7bead1d7db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 3433 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3433
