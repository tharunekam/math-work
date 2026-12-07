import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case9 : SoundCase 9 (build 9) := by decide +kernel

#print axioms case9
end W51.CombMatrix
