import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4513
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[57]? = some 4513 ∧
    ordinaryCells[57]? = some 0x780f575f6baeb7ebedd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4513 0x780f575f6baeb7ebedd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 4513 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4513
