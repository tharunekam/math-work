import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24121
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[820]? = some 24121 ∧
    ordinaryCells[820]? = some 0xf007d5d75f77d5f6d7d58ea3b51ba375d5f7fdd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24121 0xf007d5d75f77d5f6d7d58ea3b51ba375d5f7fdd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 24121 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24121
