import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles15277
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[45]? = some 15277 ∧
    sixHolesCells[45]? = some 0xdc7d01dfeffabbdfb7d5bfa836da3001b07d5d75affffbfffeabfabafb5db4007d5f56d638757ebab0075d63aed6eb6fabead6f6b77d0001d01d6d1d75bdeaebb5bfa8ddabbb7bd777bbdefab4763afb6d6beaed40 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 15277 0xdc7d01dfeffabbdfb7d5bfa836da3001b07d5d75affffbfffeabfabafb5db4007d5f56d638757ebab0075d63aed6eb6fabead6f6b77d0001d01d6d1d75bdeaebb5bfa8ddabbb7bd777bbdefab4763afb6d6beaed40 = true := by decide +kernel

theorem closed : (searchMode 15277 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles15277
