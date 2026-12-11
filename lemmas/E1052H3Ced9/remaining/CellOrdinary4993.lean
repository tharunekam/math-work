import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4993
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[74]? = some 4993 ∧
    ordinaryCells[74]? = some 0x1e003ed75b1faeac6ffabb683ada0dbdbdebbbddef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4993 0x1e003ed75b1faeac6ffabb683ada0dbdbdebbbddef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 4993 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4993
