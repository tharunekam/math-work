import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21221
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[698]? = some 21221 ∧
    ordinaryCells[698]? = some 0xfedae03efabb5bd5f6edd5ff6add608631ddb5b7d6ed1d006031d5e0340f5b6b5e37bebeff5ff6adea300000075d404c01e8db7eafeaed77477b463a27537a7d7d5b7bdead76ec063afabbd77bfafeddeedef7d5a3b6bedbab5b35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21221 0xfedae03efabb5bd5f6edd5ff6add608631ddb5b7d6ed1d006031d5e0340f5b6b5e37bebeff5ff6adea300000075d404c01e8db7eafeaed77477b463a27537a7d7d5b7bdead76ec063afabbd77bfafeddeedef7d5a3b6bedbab5b35 = true := by decide +kernel

theorem closed : (searchMode 21221 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21221
