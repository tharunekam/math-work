import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14957
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[448]? = some 14957 ∧
    ordinaryCells[448]? = some 0x3ed6c0077dfdff51ff7fd5d6d0740758f58ec18ec76ebf5ffff6add63f7eddbeaebbadd5ed1dda3fedd75d68db7bb7fda0fadaf7bd7bddbfeddbdf77bead1f6bfedbab5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14957 0x3ed6c0077dfdff51ff7fd5d6d0740758f58ec18ec76ebf5ffff6add63f7eddbeaebbadd5ed1dda3fedd75d68db7bb7fda0fadaf7bd7bddbfeddbdf77bead1f6bfedbab5b2d = true := by decide +kernel

theorem closed : (searchMode 14957 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14957
