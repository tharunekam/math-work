import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles2729
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[1]? = some 2729 ∧
    sixHolesCells[1]? = some 0x1e000000000f6ddef576dbdda80eb5d75f5beaef558fbea3aeed0741b6befabafb6ba80375b1bebeb413adf46fb1beddb76eef7affb5751d7fd5db4180ed1daeffaffbfed75daea0dbdbdebbbddef7d5a37db6b5b36 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 2729 0x1e000000000f6ddef576dbdda80eb5d75f5beaef558fbea3aeed0741b6befabafb6ba80375b1bebeb413adf46fb1beddb76eef7affb5751d7fd5db4180ed1daeffaffbfed75daea0dbdbdebbbddef7d5a37db6b5b36 = true := by decide +kernel

theorem closed : (searchMode 2729 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles2729
