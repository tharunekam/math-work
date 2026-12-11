import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles17581
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[55]? = some 17581 ∧
    sixHolesCells[55]? = some 0xf7b5f6b01f7d5f6d6dfd7fd5f5ff56bb5b476bb5bb5b6b757fdab6c7dadda03ada360371ed7bb7fda3b77683a3afb576ac7ad8f6eaed7bd7bddedbfedf63df77bead07b5f5b5fedbab5b3a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 17581 0xf7b5f6b01f7d5f6d6dfd7fd5f5ff56bb5b476bb5bb5b6b757fdab6c7dadda03ada360371ed7bb7fda3b77683a3afb576ac7ad8f6eaed7bd7bddedbfedf63df77bead07b5f5b5fedbab5b3a = true := by decide +kernel

theorem closed : (searchMode 17581 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles17581
