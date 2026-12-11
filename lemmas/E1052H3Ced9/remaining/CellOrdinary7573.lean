import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7573
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[167]? = some 7573 ∧
    ordinaryCells[167]? = some 0x1f6bed6003affbfebb75f5603efabb6bb5b018c71beaebad6bebeb5ff6adbaffa8efa8fabebed776faf6fad01f5b7aeb7d401f56ddb1ed76bb775d1d75a37fdbd5f6f5eedff6bd076c6daffbfebdbb77bbd7bddbfedc7d5efbbdf568edaf6bef5fedbab5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7573 0x1f6bed6003affbfebb75f5603efabb6bb5b018c71beaebad6bebeb5ff6adbaffa8efa8fabebed776faf6fad01f5b7aeb7d401f56ddb1ed76bb775d1d75a37fdbd5f6f5eedff6bd076c6daffbfebdbb77bbd7bddbfedc7d5efbbdf568edaf6bef5fedbab5b2f = true := by decide +kernel

theorem closed : (searchMode 7573 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7573
