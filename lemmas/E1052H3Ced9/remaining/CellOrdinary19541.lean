import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19541
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[629]? = some 19541 ∧
    ordinaryCells[629]? = some 0x9eb808756d7d5aeb60fb6b001da0eeb76dd77ff543df51f7f576ba03eb1d5edd5debafedab121d5b5ff5189eeef7beadf51dafb575aeb75ebfb407adf7d47db5f7d6b66c6dd41d1d8ec6c6ff5ff6add6ed1ff6eebead1b7b7bd777890efa936d6dbd75df7bfb6ef6fbdf568c7db000000006e8ed6daeadd2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19541 0x9eb808756d7d5aeb60fb6b001da0eeb76dd77ff543df51f7f576ba03eb1d5edd5debafedab121d5b5ff5189eeef7beadf51dafb575aeb75ebfb407adf7d47db5f7d6b66c6dd41d1d8ec6c6ff5ff6add6ed1ff6eebead1b7b7bd777890efa936d6dbd75df7bfb6ef6fbdf568c7db000000006e8ed6daeadd2e = true := by decide +kernel

theorem closed : (searchMode 19541 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19541
