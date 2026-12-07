import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case3 : SoundCase 3 (build 3) := by decide +kernel

#print axioms case3
end W51.CombMatrix
