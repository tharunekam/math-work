import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16061
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[492]? = some 16061 ∧
    ordinaryCells[492]? = some 0x1e0003b7476ea3aed7776bb7dfa80e3abb6bbd77dd01b75dbaeaebed7500131ba37f5faebdff7dff5f56eb768e3ada273fd7fdffff5ff7fffd75debed751b7b7bd777bef7d5a37db6b5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16061 0x1e0003b7476ea3aed7776bb7dfa80e3abb6bbd77dd01b75dbaeaebed7500131ba37f5faebdff7dff5f56eb768e3ada273fd7fdffff5ff7fffd75debed751b7b7bd777bef7d5a37db6b5b32 = true := by decide +kernel

theorem closed : (searchMode 16061 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16061
