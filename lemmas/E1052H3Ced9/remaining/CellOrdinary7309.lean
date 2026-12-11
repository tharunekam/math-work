import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7309
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[156]? = some 7309 ∧
    ordinaryCells[156]? = some 0xf01f7d5d6ebbd7fdabaeb7683add1b7b7bd777bef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7309 0xf01f7d5d6ebbd7fdabaeb7683add1b7b7bd777bef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 7309 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7309
