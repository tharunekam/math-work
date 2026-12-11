import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19069
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[607]? = some 19069 ∧
    ordinaryCells[607]? = some 0xed7001f6badbf5d5b6ed7beb475b46fbfd7abbb7df7d7af6ef77bdf568ed7db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19069 0xed7001f6badbf5d5b6ed7beb475b46fbfd7abbb7df7d7af6ef77bdf568ed7db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 19069 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19069
