import W51CombMatrixBuilder

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.CombMatrix

theorem case12 : SoundCase 12 (build 12) := by decide +kernel

#print axioms case12

theorem sharp12 : (sweep (build 12) 43).2.testBit ((7*235594)%(build 12).period)=true := by decide +kernel

#print axioms sharp12
end W51.CombMatrix
