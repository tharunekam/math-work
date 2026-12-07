import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case0 : SoundCase 0 (build 0) := by decide +kernel

#print axioms case0
end W51.CombMatrix
