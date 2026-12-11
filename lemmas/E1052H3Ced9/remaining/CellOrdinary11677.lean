import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11677
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[313]? = some 11677 ∧
    ordinaryCells[313]? = some 0x7803bb5feffabadeffbbebdbeaeafaa137dd0001eed1beeb5ffff7fffd57d5d75d7b5db683fffeffffb7abb5bea375776eef5ddeef7bead1d7db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11677 0x7803bb5feffabadeffbbebdbeaeafaa137dd0001eed1beeb5ffff7fffd57d5d75d7b5db683fffeffffb7abb5bea375776eef5ddeef7bead1d7db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 11677 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11677
