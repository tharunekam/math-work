import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12757
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[363]? = some 12757 ∧
    ordinaryCells[363]? = some 0xf7af5deb007df576b6f5ddaeadb1da03f5beb7bf6bdfb5ff547d6eeb68dbf6bdfb5af7debd7dfd5df6b6f5ef5debdf7bfec77f7dff6ffbd5a09bd1eb7ddbab5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12757 0xf7af5deb007df576b6f5ddaeadb1da03f5beb7bf6bdfb5ff547d6eeb68dbf6bdfb5af7debd7dfd5df6b6f5ef5debdf7bfec77f7dff6ffbd5a09bd1eb7ddbab5b2b = true := by decide +kernel

theorem closed : (searchMode 12757 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12757
