import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case6 : SoundCase 6 (build 6) := by decide +kernel

#print axioms case6
end W51.CombMatrix
