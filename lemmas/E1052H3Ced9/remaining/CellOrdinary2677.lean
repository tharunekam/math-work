import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary2677
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[2]? = some 2677 ∧
    ordinaryCells[2]? = some 0xfedae03a0f1d1be377df68dd75dd6edbabbb7bdf7fab07e803aeb1f1efa3fdff7fdff7fdffb56d83aebb6b6d061db6d77fdd7fbfebeb5efaffbd5dd5bbb47dafab4600edb5f5ddea3ef5bb51d006eb7d75adbdef56bb76376badf6b77bfafeddeedef7d5a3b6bedbab5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 2677 0xfedae03a0f1d1be377df68dd75dd6edbabbb7bdf7fab07e803aeb1f1efa3fdff7fdff7fdffb56d83aebb6b6d061db6d77fdd7fbfebeb5efaffbd5dd5bbb47dafab4600edb5f5ddea3ef5bb51d006eb7d75adbdef56bb76376badf6b77bfafeddeedef7d5a3b6bedbab5b32 = true := by decide +kernel

theorem closed : (searchMode 2677 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary2677
