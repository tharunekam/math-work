import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13049
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[376]? = some 13049 ∧
    ordinaryCells[376]? = some 0x1e0037683a3b1dbbdfdff7fd47aebbafdfeeffbfeffafab407eb5dac0758e3b063b1dd7a03d06eb5daf076bab8ee3bfffaffffbfffeffffbfffeab76eaebfeaed07fdffb7df6bead1fafad6fafbd7da8dbdbdebbbddef7d5a37db6b5b33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13049 0x1e0037683a3b1dbbdfdff7fd47aebbafdfeeffbfeffafab407eb5dac0758e3b063b1dd7a03d06eb5daf076bab8ee3bfffaffffbfffeffffbfffeab76eaebfeaed07fdffb7df6bead1fafad6fafbd7da8dbdbdebbbddef7d5a37db6b5b33 = true := by decide +kernel

theorem closed : (searchMode 13049 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13049
