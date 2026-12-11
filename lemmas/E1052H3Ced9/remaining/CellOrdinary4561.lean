import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4561
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[60]? = some 4561 ∧
    ordinaryCells[60]? = some 0xed7001f7d5d6deaf5d5b6ed7beb475b46fbfd7abbb7df7d7af6ef77bdf568ed7db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4561 0xed7001f7d5d6deaf5d5b6ed7beb475b46fbfd7abbb7df7d7af6ef77bdf568ed7db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 4561 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4561
