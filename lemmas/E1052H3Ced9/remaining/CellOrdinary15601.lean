import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15601
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[476]? = some 15601 ∧
    ordinaryCells[476]? = some 0x1e0003e8eef7aed603efabbfdff575b5bd63dbb75deac007fd51d01d1d13a27aef5d463afebeaed001da3b5ebd5f76df57fa3ada3b5bd6bdbdebbbddef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15601 0x1e0003e8eef7aed603efabbfdff575b5bd63dbb75deac007fd51d01d1d13a27aef5d463afebeaed001da3b5ebd5f76df57fa3ada3b5bd6bdbdebbbddef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 15601 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15601
