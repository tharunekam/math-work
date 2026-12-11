import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21121
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[694]? = some 21121 ∧
    ordinaryCells[694]? = some 0x1e0000eba036ebd776a37df5dba8fb5d6ea0e375d6bab75bb4004f7bfd7fdaebdeed751b7b7bd777bef7d5a37db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21121 0x1e0000eba036ebd776a37df5dba8fb5d6ea0e375d6bab75bb4004f7bfd7fdaebdeed751b7b7bd777bef7d5a37db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 21121 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21121
