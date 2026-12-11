import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4021
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[40]? = some 4021 ∧
    ordinaryCells[40]? = some 0x3c01f7bbdf57dac7f7f575b07ffd57ebffed5bb6f5f576803affb7abab01fd6b71efbc7befa7beef7ef5d6d1ded6bdbdebbbddef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4021 0x3c01f7bbdf57dac7f7f575b07ffd57ebffed5bb6f5f576803affb7abab01fd6b71efbc7befa7beef7ef5d6d1ded6bdbdebbbddef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 4021 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4021
