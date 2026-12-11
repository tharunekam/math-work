import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13577
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[396]? = some 13577 ∧
    ordinaryCells[396]? = some 0x76b83a0fbeaed6df5d6bab6df6d1d6d1bfebd5ddbefb7aeef77bdf568ed7db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13577 0x76b83a0fbeaed6df5d6bab6df6d1d6d1bfebd5ddbefb7aeef77bdf568ed7db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 13577 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13577
