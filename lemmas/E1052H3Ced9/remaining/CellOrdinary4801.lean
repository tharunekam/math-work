import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4801
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[65]? = some 4801 ∧
    ordinaryCells[65]? = some 0xf7b5f6b006fb5d7df7db5bd5e803d68e8d1f5627bfebab6c75da03ada363bab5f57bb7fda0dbbb5bb7d5d7bd7bdddbfedf63df77bead01ed75fedbab5f5b5ded2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4801 0xf7b5f6b006fb5d7df7db5bd5e803d68e8d1f5627bfebab6c75da03ada363bab5f57bb7fda0dbbb5bb7d5d7bd7bdddbfedf63df77bead01ed75fedbab5f5b5ded2e = true := by decide +kernel

theorem closed : (searchMode 4801 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4801
