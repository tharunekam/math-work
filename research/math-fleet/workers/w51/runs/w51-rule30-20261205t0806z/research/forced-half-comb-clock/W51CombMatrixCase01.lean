import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case1 : SoundCase 1 (build 1) := by decide +kernel

#print axioms case1
end W51.CombMatrix
