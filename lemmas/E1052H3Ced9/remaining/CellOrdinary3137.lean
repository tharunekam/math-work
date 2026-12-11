import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3137
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[15]? = some 3137 ∧
    ordinaryCells[15]? = some 0x1e000df7d7adbaef51f7d5dac07d74001bbeb7d7ad7bfebeba83b5f5f6d18dd75affb51bdf77aff56faeb5f7d5f576800ffffffffbfffffffeabd680c69bdff5ff6baed7fffdad751ff56bdbdebbbddef7d5a0df6dad76bed30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3137 0x1e000df7d7adbaef51f7d5dac07d74001bbeb7d7ad7bfebeba83b5f5f6d18dd75affb51bdf77aff56faeb5f7d5f576800ffffffffbfffffffeabd680c69bdff5ff6baed7fffdad751ff56bdbdebbbddef7d5a0df6dad76bed30 = true := by decide +kernel

theorem closed : (searchMode 3137 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3137
