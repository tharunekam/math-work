import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21493
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[708]? = some 21493 ∧
    ordinaryCells[708]? = some 0xed70001d7af7befb750dd1baeaf6b7daef7df56e89d1bdbb406aeb47d6da3aed1b5ddbeed7dedf6d7d580ceaddd1d6eebed5ff7fdff6adb7daf7d68fb5dad1bfeffdffbd7abbb7df7d7aeef77bdf568ed7db6b5b33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21493 0xed70001d7af7befb750dd1baeaf6b7daef7df56e89d1bdbb406aeb47d6da3aed1b5ddbeed7dedf6d7d580ceaddd1d6eebed5ff7fdff6adb7daf7d68fb5dad1bfeffdffbd7abbb7df7d7aeef77bdf568ed7db6b5b33 = true := by decide +kernel

theorem closed : (searchMode 21493 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21493
