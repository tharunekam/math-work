import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20477
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[668]? = some 20477 ∧
    ordinaryCells[668]? = some 0x1fdb5c01ff7fd5dbdf57dbab43d1faeb407406ebd7583d6f7affffbfffeab6dd1d7768ed7d5a307dfb5f576ac6f7bd5afb6ec1ff7fd5756def7befbebfb77badb7bdf568edb5dedbab5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20477 0x1fdb5c01ff7fd5dbdf57dbab43d1faeb407406ebd7583d6f7affffbfffeab6dd1d7768ed7d5a307dfb5f576ac6f7bd5afb6ec1ff7fd5756def7befbebfb77badb7bdf568edb5dedbab5b2f = true := by decide +kernel

theorem closed : (searchMode 20477 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20477
