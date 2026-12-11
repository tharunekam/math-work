import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5081
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[78]? = some 5081 ∧
    ordinaryCells[78]? = some 0x3c7dbd01ff7fd5defab5df5a26dbd01eba0fa8fabdad76bad7fffdffff55daed7d5da0ffffbfffeab76b68fab5edef5ddeef7bead1e8df6dad7d5f6d31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5081 0x3c7dbd01ff7fd5defab5df5a26dbd01eba0fa8fabdad76bad7fffdffff55daed7d5da0ffffbfffeab76b68fab5edef5ddeef7bead1e8df6dad7d5f6d31 = true := by decide +kernel

theorem closed : (searchMode 5081 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5081
