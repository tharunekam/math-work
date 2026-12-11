import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16573
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[513]? = some 16573 ∧
    ordinaryCells[513]? = some 0xf00018df7da0dedbafabb6b01faffbfeea3d7adf5f57683efab68eb7b7bd777bef7d5a37db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16573 0xf00018df7da0dedbafabb6b01faffbfeea3d7adf5f57683efab68eb7b7bd777bef7d5a37db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 16573 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16573
