import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13933
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[415]? = some 13933 ∧
    ordinaryCells[415]? = some 0x3b5c001db8eb47f57df5771dddaed7df7db5bd7f5fd6bfa3afafab7e3faebd7bfebfed5b60e0c006d8df7f7f7f5fdead7db5bda3feebfdffbfedfdd7d5a37d535d3dfb5ff56bb76efb5befebfb77bb7bdf568ed7db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13933 0x3b5c001db8eb47f57df5771dddaed7df7db5bd7f5fd6bfa3afafab7e3faebd7bfebfed5b60e0c006d8df7f7f7f5fdead7db5bda3feebfdffbfedfdd7d5a37d535d3dfb5ff56bb76efb5befebfb77bb7bdf568ed7db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 13933 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13933
