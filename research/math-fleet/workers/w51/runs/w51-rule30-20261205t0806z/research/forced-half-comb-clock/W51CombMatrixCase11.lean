import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case11 : SoundCase 11 (build 11) := by decide +kernel

#print axioms case11

theorem sharp11 : (sweep (build 11) 43).2.testBit ((7*314090)%(build 11).period)=true := by decide +kernel

#print axioms sharp11
end W51.CombMatrix
