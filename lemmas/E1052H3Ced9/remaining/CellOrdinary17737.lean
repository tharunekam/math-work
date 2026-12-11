import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17737
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[554]? = some 17737 ∧
    ordinaryCells[554]? = some 0x78009d7475d7daebaea0fd7dbab5d6ed0000400f0001003dffff575defad751b7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17737 0x78009d7475d7daebaea0fd7dbab5d6ed0000400f0001003dffff575defad751b7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 17737 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17737
