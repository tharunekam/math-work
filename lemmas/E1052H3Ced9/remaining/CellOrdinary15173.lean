import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15173
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[460]? = some 15173 ∧
    ordinaryCells[460]? = some 0x3c07df576b75f5d6babaeb7683add1b7b7bd777bef7d5a37db6b5b27 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15173 0x3c07df576b75f5d6babaeb7683add1b7b7bd777bef7d5a37db6b5b27 = true := by decide +kernel

theorem closed : (searchMode 15173 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15173
