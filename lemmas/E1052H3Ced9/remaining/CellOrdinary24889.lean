import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24889
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[845]? = some 24889 ∧
    ordinaryCells[845]? = some 0xfb5d603feffabadbafab5ebfffeffffaadb76eb5ed01d6d1b75eedff683a37d1d1bebed7dbd757eadd776f7af7bb7fdbedbdf77bead1f6bfedbab5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24889 0xfb5d603feffabadbafab5ebfffeffffaadb76eb5ed01d6d1b75eedff683a37d1d1bebed7dbd757eadd776f7af7bb7fdbedbdf77bead1f6bfedbab5b2c = true := by decide +kernel

theorem closed : (searchMode 24889 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24889
