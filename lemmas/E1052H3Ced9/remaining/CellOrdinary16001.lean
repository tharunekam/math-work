import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16001
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[490]? = some 16001 ∧
    ordinaryCells[490]? = some 0x1e003ed75b1faeadd6ffabb41d6d1daebafb6eae8dbdbdebbbddef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16001 0x1e003ed75b1faeadd6ffabb41d6d1daebafb6eae8dbdbdebbbddef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 16001 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16001
