import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20161
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[655]? = some 20161 ∧
    ordinaryCells[655]? = some 0xed7001f6badd6fad7ebabeaeb5dafabb5efad01eabada3eafbfd7abbb7df7d7af6ef77bdf568ed7db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20161 0xed7001f6badd6fad7ebabeaeb5dafabb5efad01eabada3eafbfd7abbb7df7d7af6ef77bdf568ed7db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 20161 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20161
