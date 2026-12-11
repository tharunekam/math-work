import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4549
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[59]? = some 4549 ∧
    ordinaryCells[59]? = some 0x1e00fbeafb6bfeffbfedf5add683f7d5ad7756ea0000eba83aff57d5d01dafeafabaebd46ee8f5bb8fabbe3eaefbefabfed5badda0dddef5ff575d751b7b7bd777bef7d5a37db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4549 0x1e00fbeafb6bfeffbfedf5add683f7d5ad7756ea0000eba83aff57d5d01dafeafabaebd46ee8f5bb8fabbe3eaefbefabfed5badda0dddef5ff575d751b7b7bd777bef7d5a37db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 4549 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4549
