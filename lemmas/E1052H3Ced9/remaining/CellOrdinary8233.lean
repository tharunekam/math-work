import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8233
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[187]? = some 8233 ∧
    ordinaryCells[187]? = some 0xdc001f7d5f6f7d5dad821bd7e8fafad7f5f5affb5603efabbdf576b5ebeaed075d68edf5b5d5ddbdebbbddef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8233 0xdc001f7d5f6f7d5dad821bd7e8fafad7f5f5affb5603efabbdf576b5ebeaed075d68edf5b5d5ddbdebbbddef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 8233 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8233
