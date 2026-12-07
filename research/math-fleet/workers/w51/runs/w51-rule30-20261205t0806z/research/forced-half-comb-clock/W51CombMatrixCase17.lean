import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case17 : SoundCase 17 (build 17) := by decide +kernel

#print axioms case17
end W51.CombMatrix
