import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13297
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[383]? = some 13297 ∧
    ordinaryCells[383]? = some 0xf01f7d5d6dc6db5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13297 0xf01f7d5d6dc6db5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 13297 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13297
