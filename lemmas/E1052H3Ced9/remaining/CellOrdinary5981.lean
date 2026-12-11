import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5981
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[105]? = some 5981 ∧
    ordinaryCells[105]? = some 0x3701ff7fd5defab7d50cebaffffbfffeabeae8fb5e0eebdeb75ed7df5d683fffeffffb7abb5bea37dabbb7dbb7aeef77bdf568ed7db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5981 0x3701ff7fd5defab7d50cebaffffbfffeabeae8fb5e0eebdeb75ed7df5d683fffeffffb7abb5bea37dabbb7dbb7aeef77bdf568ed7db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 5981 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5981
