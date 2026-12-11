import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18169
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[572]? = some 18169 ∧
    ordinaryCells[572]? = some 0xf7b5f6b00075a030759dbbdf7bfeaf5dbaffbd583f476fab77daddf7bbfffdffff7fffd56d8ebb407df56d1b0013ebfeffffdad6eb5ddbefbf57ffd7ffd56ef57bb7fda3b6b7d5debaf7af7bbdb7fdbec7beef7d5a0f6bb5fedbab5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18169 0xf7b5f6b00075a030759dbbdf7bfeaf5dbaffbd583f476fab77daddf7bbfffdffff7fffd56d8ebb407df56d1b0013ebfeffffdad6eb5ddbefbf57ffd7ffd56ef57bb7fda3b6b7d5debaf7af7bbdb7fdbec7beef7d5a0f6bb5fedbab5b31 = true := by decide +kernel

theorem closed : (searchMode 18169 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18169
