import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16993
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[525]? = some 16993 ∧
    ordinaryCells[525]? = some 0x7803aebed75d1dad8eafb6af5f6eafab7d7df576d075b475bdbdebbbddef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16993 0x7803aebed75d1dad8eafb6af5f6eafab7d7df576d075b475bdbdebbbddef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 16993 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16993
