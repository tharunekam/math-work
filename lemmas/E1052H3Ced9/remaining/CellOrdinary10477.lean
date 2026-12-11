import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10477
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[270]? = some 10477 ∧
    ordinaryCells[270]? = some 0x7803a3b76d6ddefbea375d775f6f7d5f5075ded6bd01d1d76bad1b1b75debfeffbfed5f575bb4001bdebfe3fdff7fdff6ffc7fbfebfabed7d5f51b7b7bd777bef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10477 0x7803a3b76d6ddefbea375d775f6f7d5f5075ded6bd01d1d76bad1b1b75debfeffbfed5f575bb4001bdebfe3fdff7fdff6ffc7fbfebfabed7d5f51b7b7bd777bef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 10477 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10477
