import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21101
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[693]? = some 21101 ∧
    ordinaryCells[693]? = some 0x1e000e8098f7d7576b7f7f6bafa8c7fd6bd1eb6d7ffdfffb51baf5f57683ada3b5bdbdebbbddef7d5a37db6b5b33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21101 0x1e000e8098f7d7576b7f7f6bafa8c7fd6bd1eb6d7ffdfffb51baf5f57683ada3b5bdbdebbbddef7d5a37db6b5b33 = true := by decide +kernel

theorem closed : (searchMode 21101 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21101
