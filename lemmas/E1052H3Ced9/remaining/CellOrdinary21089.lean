import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21089
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[692]? = some 21089 ∧
    ordinaryCells[692]? = some 0x3c07fdff576f7d5afdaba0eba3deaeb5ffff7fffd56eb768ed00075a07af7fffd7fffdab7b51b7b7bd777bef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21089 0x3c07fdff576f7d5afdaba0eba3deaeb5ffff7fffd56eb768ed00075a07af7fffd7fffdab7b51b7b7bd777bef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 21089 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21089
