import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19457
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[626]? = some 19457 ∧
    ordinaryCells[626]? = some 0x3c07df576b7d46375d6babeaeb7683feffb7abadf51b7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19457 0x3c07df576b7d46375d6babeaeb7683feffb7abadf51b7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 19457 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19457
