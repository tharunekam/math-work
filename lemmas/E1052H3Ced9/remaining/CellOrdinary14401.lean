import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14401
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[428]? = some 14401 ∧
    ordinaryCells[428]? = some 0x1e00eb7da375b757df575d6ba3b46375c6db5f6eadd6ed1d6d1b7b7bd777bef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14401 0x1e00eb7da375b757df575d6ba3b46375c6db5f6eadd6ed1d6d1b7b7bd777bef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 14401 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14401
