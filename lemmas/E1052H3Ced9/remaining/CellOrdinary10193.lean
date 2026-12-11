import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10193
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[259]? = some 10193 ∧
    ordinaryCells[259]? = some 0xed70000001d6bc7bb760c7683befefba83b18ddf7beadd7b7fd5d7d475b7aea3afd77fbfffeffbfffeabbfd5ad76beaed7beb4075b5daf6bdff5ff6baed7aba8fabeff5eaeedf7df5ebdbbddef7d5d4076bedb5f56ed2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10193 0xed70000001d6bc7bb760c7683befefba83b18ddf7beadd7b7fd5d7d475b7aea3afd77fbfffeffbfffeabbfd5ad76beaed7beb4075b5daf6bdff5ff6baed7aba8fabeff5eaeedf7df5ebdbbddef7d5d4076bedb5f56ed2a = true := by decide +kernel

theorem closed : (searchMode 10193 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10193
