import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles16369
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[51]? = some 16369 ∧
    sixHolesCells[51]? = some 0x1b80fffbffeafb5b1ed63ebbab75ac7ad6eb7d5d5b6bfffffed5b7b5fed76d1d75b46eaeedef5ddeef7bead1d7db6b5b3a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 16369 0x1b80fffbffeafb5b1ed63ebbab75ac7ad6eb7d5d5b6bfffffed5b7b5fed76d1d75b46eaeedef5ddeef7bead1d7db6b5b3a = true := by decide +kernel

theorem closed : (searchMode 16369 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles16369
