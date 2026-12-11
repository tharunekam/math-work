import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11497
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[308]? = some 11497 ∧
    ordinaryCells[308]? = some 0xf1def7dd001f7d4775ddeaeb1d41da36baeb5ff6a37d5ebeaed075b475bdbdebbbddef7d5a0dd746fb6d6beaed2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11497 0xf1def7dd001f7d4775ddeaeb1d41da36baeb5ff6a37d5ebeaed075b475bdbdebbbddef7d5a0dd746fb6d6beaed2a = true := by decide +kernel

theorem closed : (searchMode 11497 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11497
