import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11069
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[291]? = some 11069 ∧
    ordinaryCells[291]? = some 0x1e0003741d6db6b7476fddefeffa8ddaeebfef560fb6800feffbed7d575f6adb5efffeffffbfffeffffaadb768fed6d1b7b7bd777bef7d5a37db6b5b33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11069 0x1e0003741d6db6b7476fddefeffa8ddaeebfef560fb6800feffbed7d575f6adb5efffeffffbfffeffffaadb768fed6d1b7b7bd777bef7d5a37db6b5b33 = true := by decide +kernel

theorem closed : (searchMode 11069 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11069
