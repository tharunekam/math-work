import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21977
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[733]? = some 21977 ∧
    ordinaryCells[733]? = some 0x7803ac757da0ebaebedadfa3aebd7bfebab6dda3fedebead1b7b7bd777bef7d5a37db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21977 0x7803ac757da0ebaebedadfa3aebd7bfebab6dda3fedebead1b7b7bd777bef7d5a37db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 21977 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21977
