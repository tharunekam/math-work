import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13709
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[404]? = some 13709 ∧
    ordinaryCells[404]? = some 0x1dae0e803d53a35d6fbedefabb5b76b1baeb5ff7ab6df6d1d6d1bfebd5ddbefb7aeef77bdf568ed7db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13709 0x1dae0e803d53a35d6fbedefabb5b76b1baeb5ff7ab6df6d1d6d1bfebd5ddbefb7aeef77bdf568ed7db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 13709 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13709
