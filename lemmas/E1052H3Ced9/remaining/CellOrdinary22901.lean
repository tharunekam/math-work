import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22901
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[765]? = some 22901 ∧
    ordinaryCells[765]? = some 0x3fb6b80faf7df6bb6f5f563faffbd5b6ebbb47dada31fd471ddad77fab5dbb76b1d75befb5b6fbfafeddeedef7d5a3b6bedbab5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22901 0x3fb6b80faf7df6bb6f5f563faffbd5b6ebbb47dada31fd471ddad77fab5dbb76b1d75befb5b6fbfafeddeedef7d5a3b6bedbab5b28 = true := by decide +kernel

theorem closed : (searchMode 22901 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22901
