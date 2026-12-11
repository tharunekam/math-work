import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17909
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[558]? = some 17909 ∧
    ordinaryCells[558]? = some 0x7fd5ddbb7eaeaf8f6bb5ebd756f5803feffabb7beaead0c375ffff7fffd56d8ed01dada369eef7a36f580fb5bbadd7bd77583efab6dbdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17909 0x7fd5ddbb7eaeaf8f6bb5ebd756f5803feffabb7beaead0c375ffff7fffd56d8ed01dada369eef7a36f580fb5bbadd7bd77583efab6dbdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b2a = true := by decide +kernel

theorem closed : (searchMode 17909 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17909
