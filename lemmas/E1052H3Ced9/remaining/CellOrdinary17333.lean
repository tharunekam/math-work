import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17333
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[538]? = some 17333 ∧
    ordinaryCells[538]? = some 0x7803ed1d7df5aebf40768ed18ff5d5d75bb47febfeddd7d5d1b7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17333 0x7803ed1d7df5aebf40768ed18ff5d5d75bb47febfeddd7d5d1b7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 17333 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17333
