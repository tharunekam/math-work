import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case5 : SoundCase 5 (build 5) := by decide +kernel

#print axioms case5
end W51.CombMatrix
