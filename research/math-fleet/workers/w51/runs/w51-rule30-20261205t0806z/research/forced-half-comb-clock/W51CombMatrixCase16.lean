import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case16 : SoundCase 16 (build 16) := by decide +kernel

#print axioms case16
end W51.CombMatrix
