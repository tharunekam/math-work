import PureNumericDefault

/-! Exact original literal and registered-table position for row709.
Original certificate authorship is unchanged; replay sess-20261214-0603-a4gm. -/
namespace E1052SessionA4gm.Row709

open WitegForest WitegNumericInstructions WitegRejectedCover

def cell : Nat := 0x27f5af5b80ee8efb6d7800307dab7d5f7aba8ed5dd6eeef7f6d00001f5b5f7efea03ed075fdfd46ed7f6d7a8030183838f75d7d1ebbb41c6b59f56bf77ffafffb57abb7707beb5d75db76ebfeadd7d5da000e8fbeab1d6027bfebfedd77a034f5027bfebfedd5ef7d5ed47df7b7ad75776f7aeef07bda0f577689d6bb5bb5ed6dfdedf6ef7bead18f6d75ed6fb6edaeadd2f

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[289]? = some 10993 ∧
    ordinaryCells[289]? = some cell := by decide +kernel

end E1052SessionA4gm.Row709
