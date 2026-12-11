import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14009
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[417]? = some 14009 ∧
    ordinaryCells[417]? = some 0xf001f6badd1faeaebd7fd5da03add4dbdbdebbbddef7d5a37db6b5b27 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14009 0xf001f6badd1faeaebd7fd5da03add4dbdbdebbbddef7d5a37db6b5b27 = true := by decide +kernel

theorem closed : (searchMode 14009 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14009
