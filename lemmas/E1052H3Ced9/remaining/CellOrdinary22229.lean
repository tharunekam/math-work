import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22229
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[744]? = some 22229 ∧
    ordinaryCells[744]? = some 0x1d701f6badaf5bd1eeb6bd756ebdaf6bb6d1d7fdbab68ddabbb7b7aeef77bdf568ed7db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22229 0x1d701f6badaf5bd1eeb6bd756ebdaf6bb6d1d7fdbab68ddabbb7b7aeef77bdf568ed7db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 22229 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22229
