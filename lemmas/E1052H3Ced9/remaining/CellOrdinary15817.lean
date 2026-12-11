import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15817
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[484]? = some 15817 ∧
    ordinaryCells[484]? = some 0xf007d6f47afb5dd6ebd75f7b5bf47d13dff7fdff5d5b7daeda3fef7dd7fdefbada36bdbdebbbddef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15817 0xf007d6f47afb5dd6ebd75f7b5bf47d13dff7fdff5d5b7daeda3fef7dd7fdefbada36bdbdebbbddef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 15817 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15817
