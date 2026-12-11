import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24317
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[827]? = some 24317 ∧
    ordinaryCells[827]? = some 0xf01f7d5dad8fa83776b6f575d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24317 0xf01f7d5dad8fa83776b6f575d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 24317 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24317
