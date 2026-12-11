import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17789
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[556]? = some 17789 ∧
    ordinaryCells[556]? = some 0x3debbd75ebf51d5f56fd76bd7aeadeb001f7d5daeb63a3aeddbabbd7fdab6c7680eb68da7bb7bd1d5a3df56f58f75baf7aeeb7adbdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17789 0x3debbd75ebf51d5f56fd76bd7aeadeb001f7d5daeb63a3aeddbabbd7fdab6c7680eb68da7bb7bd1d5a3df56f58f75baf7aeeb7adbdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b2a = true := by decide +kernel

theorem closed : (searchMode 17789 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17789
