import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12841
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[367]? = some 12841 ∧
    ordinaryCells[367]? = some 0x3c07fdb5afb475f6d7d5f51f577d7b56da3689effaeafabadda0ffbfedef7abfeddd7d5f51b7b7bd777bef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12841 0x3c07fdb5afb475f6d7d5f51f577d7b56da3689effaeafabadda0ffbfedef7abfeddd7d5f51b7b7bd777bef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 12841 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12841
