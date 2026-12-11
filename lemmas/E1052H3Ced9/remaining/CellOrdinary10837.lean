import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10837
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[282]? = some 10837 ∧
    ordinaryCells[282]? = some 0xf1f401d1befbf7ddf7fabbdfb7d5ff6ad0f747636bbaeaffffbfffeab6dda3b5b46dedef5ddefbdf5680d800000376bdadaebb400076d06dd401ba8ed1b77c0075d7501b75b5eb1bdc1da0f71bddebf4756d8df6dad7d5f6d30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10837 0xf1f401d1befbf7ddf7fabbdfb7d5ff6ad0f747636bbaeaffffbfffeab6dda3b5b46dedef5ddefbdf5680d800000376bdadaebb400076d06dd401ba8ed1b77c0075d7501b75b5eb1bdc1da0f71bddebf4756d8df6dad7d5f6d30 = true := by decide +kernel

theorem closed : (searchMode 10837 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10837
