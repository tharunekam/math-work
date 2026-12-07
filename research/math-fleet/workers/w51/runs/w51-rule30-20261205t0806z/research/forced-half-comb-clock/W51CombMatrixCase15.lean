import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case15 : SoundCase 15 (build 15) := by decide +kernel

#print axioms case15
end W51.CombMatrix
