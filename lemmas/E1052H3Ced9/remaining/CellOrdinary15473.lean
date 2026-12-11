import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15473
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[471]? = some 15473 ∧
    ordinaryCells[471]? = some 0x1b80035d1d7b5de8dddbf6fbfdf7fd5f501d1b6b7aebaf6eff7dff575f6b7af5d7bfefbfebfeffffbab6ffabb4007dbc7bebefafdfabf5d75dafa8eb68dd5ddbdebbbddef7d5a37db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15473 0x1b80035d1d7b5de8dddbf6fbfdf7fd5f501d1b6b7aebaf6eff7dff575f6b7af5d7bfefbfebfeffffbab6ffabb4007dbc7bebefafdfabf5d75dafa8eb68dd5ddbdebbbddef7d5a37db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 15473 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15473
