import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case8 : SoundCase 8 (build 8) := by decide +kernel

#print axioms case8
end W51.CombMatrix
