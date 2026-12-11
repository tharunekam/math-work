import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13613
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[398]? = some 13613 ∧
    ordinaryCells[398]? = some 0x7dad800fa89effbfeffa83746ebb7bbdf57d583eb583d53aebfffeffffbfffeffffaadb76d7b407df56d1b75eedff6bf575edef5ef76ffb776bdf77bead1f6bfedbab5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13613 0x7dad800fa89effbfeffa83746ebb7bbdf57d583eb583d53aebfffeffffbfffeffffaadb76d7b407df56d1b75eedff6bf575edef5ef76ffb776bdf77bead1f6bfedbab5b2f = true := by decide +kernel

theorem closed : (searchMode 13613 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13613
