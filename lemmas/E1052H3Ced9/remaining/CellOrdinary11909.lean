import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11909
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[322]? = some 11909 ∧
    ordinaryCells[322]? = some 0x3d6ee803ef5a03edd75dbbaea3fedd5dad1b7bf7ef5ad803feffa8dd1c6eb5dbdf575621d53d7fffdffff55b6ed1daeb46deddda03a0eb7fd5ff5b5b7b776f7f6ddefbd777bdedf7ef7dfead01bfb6fab5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11909 0x3d6ee803ef5a03edd75dbbaea3fedd5dad1b7bf7ef5ad803feffa8dd1c6eb5dbdf575621d53d7fffdffff55b6ed1daeb46deddda03a0eb7fd5ff5b5b7b776f7f6ddefbd777bdedf7ef7dfead01bfb6fab5b29 = true := by decide +kernel

theorem closed : (searchMode 11909 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11909
