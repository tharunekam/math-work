import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case13 : SoundCase 13 (build 13) := by decide +kernel

#print axioms case13
end W51.CombMatrix
