import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles7489
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[23]? = some 7489 ∧
    sixHolesCells[23]? = some 0x1b800000faf51f563ad6f7effabb758027460ff7fd47fd1effb1ff55dfb6b07df57dadbfafad7fdab6ebfeafaf7d6800faeb6beb7d7fdbabdb5d1d6d1beaeedf77aeef77bdf568ed7db6b5b38 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 7489 0x1b800000faf51f563ad6f7effabb758027460ff7fd47fd1effb1ff55dfb6b07df57dadbfafad7fdab6ebfeafaf7d6800faeb6beb7d7fdbabdb5d1d6d1beaeedf77aeef77bdf568ed7db6b5b38 = true := by decide +kernel

theorem closed : (searchMode 7489 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles7489
