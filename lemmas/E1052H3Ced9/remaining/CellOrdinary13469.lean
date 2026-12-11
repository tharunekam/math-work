import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13469
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[391]? = some 13469 ∧
    ordinaryCells[391]? = some 0x75d1f5ffdffd5daf563bbbf7efd5b7406f68ded7feb6d803ed76daeb75d6fd7575d6ed075d746dedebbbef7f6ddefbd777bf6fbf7beff5680ddadfb6fab5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13469 0x75d1f5ffdffd5daf563bbbf7efd5b7406f68ded7feb6d803ed76daeb75d6fd7575d6ed075d746dedebbbef7f6ddefbd777bf6fbf7beff5680ddadfb6fab5b2b = true := by decide +kernel

theorem closed : (searchMode 13469 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13469
