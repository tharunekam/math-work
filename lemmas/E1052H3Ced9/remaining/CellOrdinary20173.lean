import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20173
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[656]? = some 20173 ∧
    ordinaryCells[656]? = some 0x76b80000375b1f5e8fb47defabab1a37d5fefbeae836b5dda89b475aed76ebdbb5ff7ab01eaebad7fffdffff7fdab6dd7beb47dafb6b46fbfd7abbb7df7d7af6ef77bdf568ed7db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20173 0x76b80000375b1f5e8fb47defabab1a37d5fefbeae836b5dda89b475aed76ebdbb5ff7ab01eaebad7fffdffff7fdab6dd7beb47dafb6b46fbfd7abbb7df7d7af6ef77bdf568ed7db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 20173 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20173
