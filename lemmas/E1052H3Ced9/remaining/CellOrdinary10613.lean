import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10613
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[276]? = some 10613 ∧
    ordinaryCells[276]? = some 0x76b8f46f5a00035d75d776fa8fbeaed6deb401fbe8f6faea0fbe8f6faea3eae375d6bfed5d6bb5f575efad01d6f5effaffb5d76bb5d7fab5d47d5ff5eaeedf7df5ebbbddef7d5d4076bedb5f56ed32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10613 0x76b8f46f5a00035d75d776fa8fbeaed6deb401fbe8f6faea0fbe8f6faea3eae375d6bfed5d6bb5f575efad01d6f5effaffb5d76bb5d7fab5d47d5ff5eaeedf7df5ebbbddef7d5d4076bedb5f56ed32 = true := by decide +kernel

theorem closed : (searchMode 10613 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10613
