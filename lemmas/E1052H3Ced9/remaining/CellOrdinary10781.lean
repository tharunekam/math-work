import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10781
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[281]? = some 10781 ∧
    ordinaryCells[281]? = some 0xf01f6badbf6af5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10781 0xf01f6badbf6af5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 10781 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10781
