import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case2 : SoundCase 2 (build 2) := by decide +kernel

#print axioms case2
end W51.CombMatrix
