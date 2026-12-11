import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14081
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[418]? = some 14081 ∧
    ordinaryCells[418]? = some 0xfb5b00076ba3a3ada3b7d5b5f7d41d77beba831baed7efb7debedf6d75d5ebeddba8098ed1ddef7fd77fbfebfed5d75baf6803fedebefab68dbaf76ffb5db7bdebdeedff6eebdf77bead1f6bfedbab5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14081 0xfb5b00076ba3a3ada3b7d5b5f7d41d77beba831baed7efb7debedf6d75d5ebeddba8098ed1ddef7fd77fbfebfed5d75baf6803fedebefab68dbaf76ffb5db7bdebdeedff6eebdf77bead1f6bfedbab5b2f = true := by decide +kernel

theorem closed : (searchMode 14081 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14081
