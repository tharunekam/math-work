import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6317
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[117]? = some 6317 ∧
    ordinaryCells[117]? = some 0xf007daefbeae8dbabafb6bd5fa037fbfebab75bb47fd77f50eb5b5eb5e027bfe809effa3fdff7fdbaff7fd7fdeefabfeaf51b7b7bd777bef7d5a37db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6317 0xf007daefbeae8dbabafb6bd5fa037fbfebab75bb47fd77f50eb5b5eb5e027bfe809effa3fdff7fdbaff7fd7fdeefabfeaf51b7b7bd777bef7d5a37db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 6317 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6317
