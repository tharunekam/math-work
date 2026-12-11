import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24281
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[826]? = some 24281 ∧
    ordinaryCells[826]? = some 0x3fb6b800ebed75d60ebaf5bdf5d5bd7afabb5dda0ebfedada3db41faf57d5f7ed6b1ebc7c07683beafbf7ef57576edbdf56f5d7adeb77bfafeddeedef7d5a3b6bedbab5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24281 0x3fb6b800ebed75d60ebaf5bdf5d5bd7afabb5dda0ebfedada3db41faf57d5f7ed6b1ebc7c07683beafbf7ef57576edbdf56f5d7adeb77bfafeddeedef7d5a3b6bedbab5b2a = true := by decide +kernel

theorem closed : (searchMode 24281 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24281
