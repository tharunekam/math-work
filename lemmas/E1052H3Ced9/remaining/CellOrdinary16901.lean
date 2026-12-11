import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16901
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[522]? = some 16901 ∧
    ordinaryCells[522]? = some 0x7800031f57c6f7d4768031fd5d1f7d5f1baeedf5f57575d7d6f5a000003bd406eba3bd41debad7ad76bfeffbfed5badda3feffffaeebead1b7b7bd777bef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16901 0x7800031f57c6f7d4768031fd5d1f7d5f1baeedf5f57575d7d6f5a000003bd406eba3bd41debad7ad76bfeffbfed5badda3feffffaeebead1b7b7bd777bef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 16901 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16901
