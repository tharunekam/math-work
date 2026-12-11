import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9533
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[237]? = some 9533 ∧
    ordinaryCells[237]? = some 0x1dae003abfdff576bab75d75affffbfffeab6dd7beb475b46fbfd7abbb7df7d7af6ef77bdf568ed7db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9533 0x1dae003abfdff576bab75d75affffbfffeab6dd7beb475b46fbfd7abbb7df7d7af6ef77bdf568ed7db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 9533 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9533
