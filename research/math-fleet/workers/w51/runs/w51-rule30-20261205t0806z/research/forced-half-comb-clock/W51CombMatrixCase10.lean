import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case10 : SoundCase 10 (build 10) := by decide +kernel

#print axioms case10
end W51.CombMatrix
