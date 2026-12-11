import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11317
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[301]? = some 11317 ∧
    ordinaryCells[301]? = some 0x3bb7af5deb007f6badbf5d5b63b419eb6b49b7b6da3ada36935bdb6d7bef46edd7af7aef5efef7bfec77f7dff6ffbd5a0f475db6b7ddbab5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11317 0x3bb7af5deb007f6badbf5d5b63b419eb6b49b7b6da3ada36935bdb6d7bef46edd7af7aef5efef7bfec77f7dff6ffbd5a0f475db6b7ddbab5b28 = true := by decide +kernel

theorem closed : (searchMode 11317 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11317
