import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6449
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[123]? = some 6449 ∧
    ordinaryCells[123]? = some 0x13db5c1db1ed7dfeb6dafaddadfded01f7d5dad8c75d75aeadb768eb68dbdbdebbbc4f6ebdbbbbef7d5a31b68ea038eedf7fdac049a4def6ffbbfffdab5b7db75edb5d5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6449 0x13db5c1db1ed7dfeb6dafaddadfded01f7d5dad8c75d75aeadb768eb68dbdbdebbbc4f6ebdbbbbef7d5a31b68ea038eedf7fdac049a4def6ffbbfffdab5b7db75edb5d5b2d = true := by decide +kernel

theorem closed : (searchMode 6449 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6449
