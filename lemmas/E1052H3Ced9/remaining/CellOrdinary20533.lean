import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20533
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[671]? = some 20533 ∧
    ordinaryCells[671]? = some 0xf001f6bad8f57aeac6ffabb683ada0dbdbdebbbddef7d5a37db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20533 0xf001f6bad8f57aeac6ffabb683ada0dbdbdebbbddef7d5a37db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 20533 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20533
