import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20873
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[684]? = some 20873 ∧
    ordinaryCells[684]? = some 0xf01d7fdff51defabfeffad686a75d01c75a863ad78ffff5ffff7fffd56eb768ffffb776bead1b7b7bd777bef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20873 0xf01d7fdff51defabfeffad686a75d01c75a863ad78ffff5ffff7fffd56eb768ffffb776bead1b7b7bd777bef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 20873 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20873
