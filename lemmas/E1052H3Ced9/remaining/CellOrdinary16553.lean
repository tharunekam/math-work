import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16553
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[511]? = some 16553 ∧
    ordinaryCells[511]? = some 0x3c0137df6bafabeafd7fdffb57d5d6ed001d7f5ff1feffabadf51b7b7bd777bef7d5a37db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16553 0x3c0137df6bafabeafd7fdffb57d5d6ed001d7f5ff1feffabadf51b7b7bd777bef7d5a37db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 16553 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16553
