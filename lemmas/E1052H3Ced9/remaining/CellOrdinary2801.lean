import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary2801
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[6]? = some 2801 ∧
    ordinaryCells[6]? = some 0x1e0003efa8fbeaeb683deb47bd689ebaf5d58ebfeaeda0ffb75d75a0dbdbdebbbddef7d5a37db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 2801 0x1e0003efa8fbeaeb683deb47bd689ebaf5d58ebfeaeda0ffb75d75a0dbdbdebbbddef7d5a37db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 2801 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary2801
