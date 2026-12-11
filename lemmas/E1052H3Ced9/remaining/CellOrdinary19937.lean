import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19937
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[643]? = some 19937 ∧
    ordinaryCells[643]? = some 0x1e00dafb475f6d18fd1d13dff5d46ed7afabb41ff6f5f568db5bdbdebbbddef7d5a37db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19937 0x1e00dafb475f6d18fd1d13dff5d46ed7afabb41ff6f5f568db5bdbdebbbddef7d5a37db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 19937 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19937
