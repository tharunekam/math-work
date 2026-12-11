import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22709
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[758]? = some 22709 ∧
    ordinaryCells[758]? = some 0x777af5deb001efab5f6baeb7af5d7bebab6c7683f6b7eadeda3ada36fd5bdb5efbd1badb5d7af7aef5efef7bfec77f7dff6ffbd5a0f475db6b7ddbab5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22709 0x777af5deb001efab5f6baeb7af5d7bebab6c7683f6b7eadeda3ada36fd5bdb5efbd1badb5d7af7aef5efef7bfec77f7dff6ffbd5a0f475db6b7ddbab5b2d = true := by decide +kernel

theorem closed : (searchMode 22709 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22709
