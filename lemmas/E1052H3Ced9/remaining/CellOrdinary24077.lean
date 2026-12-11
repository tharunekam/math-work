import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24077
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[816]? = some 24077 ∧
    ordinaryCells[816]? = some 0x7f6d70076fbefabafab71b75affbff6ad83b6df5a3b5d68003b7fd6baebafaf6ebda00dadbd4751d6b75d5d7fdab777ddb76ea3ada30137afeab121d5b41da3b6f636f603af6a07beadbf56f6ffabfffedabb763aeb7b7b5ea6ddaeb7d7d6b5ebdbb6bededfd7f6ef76f7bead1db5dedbab5b34 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24077 0x7f6d70076fbefabafab71b75affbff6ad83b6df5a3b5d68003b7fd6baebafaf6ebda00dadbd4751d6b75d5d7fdab777ddb76ea3ada30137afeab121d5b41da3b6f636f603af6a07beadbf56f6ffabfffedabb763aeb7b7b5ea6ddaeb7d7d6b5ebdbb6bededfd7f6ef76f7bead1db5dedbab5b34 = true := by decide +kernel

theorem closed : (searchMode 24077 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24077
