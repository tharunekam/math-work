import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5521
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[89]? = some 5521 ∧
    ordinaryCells[89]? = some 0x3c007683df46eaef7d47df575803d5db7571b6efeb41dc1bac7d1f5d6bf5ff6a3aeb6ddd6bb5f576800e8ebadff57fdff6f5a0ff5ff6ffb75d7dad1f56bdbdebbbddef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5521 0x3c007683df46eaef7d47df575803d5db7571b6efeb41dc1bac7d1f5d6bf5ff6a3aeb6ddd6bb5f576800e8ebadff57fdff6f5a0ff5ff6ffb75d7dad1f56bdbdebbbddef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 5521 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5521
