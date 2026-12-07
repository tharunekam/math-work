import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case14 : SoundCase 14 (build 14) := by decide +kernel

#print axioms case14
end W51.CombMatrix
