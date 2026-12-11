import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles3037
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[4]? = some 3037 ∧
    sixHolesCells[4]? = some 0x76b8003df7daebeac1dd75affbfeffb56ebd7d5ed7b68009e3adfd7fd6dbadf51f7b68f5f5803abe3b76df7dad8ebd7d5d5dbb4f5befd777bb7bdf5683ea3b6bbdb6b5bb6ebd38 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 3037 0x76b8003df7daebeac1dd75affbfeffb56ebd7d5ed7b68009e3adfd7fd6dbadf51f7b68f5f5803abe3b76df7dad8ebd7d5d5dbb4f5befd777bb7bdf5683ea3b6bbdb6b5bb6ebd38 = true := by decide +kernel

theorem closed : (searchMode 3037 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles3037
