import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16493
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[510]? = some 16493 ∧
    ordinaryCells[510]? = some 0x7803bee8ebbefd6bafd00183183747fafabaeb768027bfeddd7d5d1b7b7bd777bef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16493 0x7803bee8ebbefd6bafd00183183747fafabaeb768027bfeddd7d5d1b7b7bd777bef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 16493 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16493
