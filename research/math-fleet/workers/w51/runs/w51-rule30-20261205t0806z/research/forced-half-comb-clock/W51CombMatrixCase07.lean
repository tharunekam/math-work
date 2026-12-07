import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case7 : SoundCase 7 (build 7) := by decide +kernel

#print axioms case7
end W51.CombMatrix
