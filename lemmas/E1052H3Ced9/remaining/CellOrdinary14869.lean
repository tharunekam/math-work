import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14869
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[446]? = some 14869 ∧
    ordinaryCells[446]? = some 0x3dbd7d600fbeaed6fabd5f5f5affb57d5d6ebb47400634debfefaffafeffb7feebefabadf51b7af7de89dda36ed75ef5ef5debdf7bfedf5775ebbfbeeffbd5a3eb6f7ddbab5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14869 0x3dbd7d600fbeaed6fabd5f5f5affb57d5d6ebb47400634debfefaffafeffb7feebefabadf51b7af7de89dda36ed75ef5ef5debdf7bfedf5775ebbfbeeffbd5a3eb6f7ddbab5b2f = true := by decide +kernel

theorem closed : (searchMode 14869 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14869
