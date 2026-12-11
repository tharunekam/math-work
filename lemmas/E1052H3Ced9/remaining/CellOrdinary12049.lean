import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12049
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[329]? = some 12049 ∧
    ordinaryCells[329]? = some 0x6e003ea0003beefafb577dfdff5ff6b47477d68c6ebad751d803b7ad06ebaea3d5feeaff757abbbef7f6d7ed7dafa035feffabb7beaeaddac0757475d6bfffeffffaadbaf6bb68ed6d1bb5776f6f5ddeef7bead07dadbb1dafb6d6beaed35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12049 0x6e003ea0003beefafb577dfdff5ff6b47477d68c6ebad751d803b7ad06ebaea3d5feeaff757abbbef7f6d7ed7dafa035feffabb7beaeaddac0757475d6bfffeffffaadbaf6bb68ed6d1bb5776f6f5ddeef7bead07dadbb1dafb6d6beaed35 = true := by decide +kernel

theorem closed : (searchMode 12049 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12049
