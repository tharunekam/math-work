import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23197
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[777]? = some 23197 ∧
    ordinaryCells[777]? = some 0x3c01d6fbf50075fabb5ad7bebed5dad8003b5c0006ebad7feeadb768ebad1b7b7bd777bef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23197 0x3c01d6fbf50075fabb5ad7bebed5dad8003b5c0006ebad7feeadb768ebad1b7b7bd777bef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 23197 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23197
