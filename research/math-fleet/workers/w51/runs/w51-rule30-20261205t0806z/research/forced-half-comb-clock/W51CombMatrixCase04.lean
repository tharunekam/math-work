import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case4 : SoundCase 4 (build 4) := by decide +kernel

#print axioms case4
end W51.CombMatrix
