import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12149
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[335]? = some 12149 ∧
    ordinaryCells[335]? = some 0x3b5c06f5f5aebd6ef7407daeed75d6c7ebab6df7d68ebad1bfebd5ddbefb7aeef77bdf568ed7db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12149 0x3b5c06f5f5aebd6ef7407daeed75d6c7ebab6df7d68ebad1bfebd5ddbefb7aeef77bdf568ed7db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 12149 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12149
