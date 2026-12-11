import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9341
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[229]? = some 9341 ∧
    ordinaryCells[229]? = some 0x1ef6bed600fbeaed6c7a36d756baeb5d5b75fed1f6d76d01d6d1b13afbbd5eedff683ebbfdafd5d7bd7bdddbfedf6377ddefaba803daef6bfdb757d5aed30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9341 0x1ef6bed600fbeaed6c7a36d756baeb5d5b75fed1f6d76d01d6d1b13afbbd5eedff683ebbfdafd5d7bd7bdddbfedf6377ddefaba803daef6bfdb757d5aed30 = true := by decide +kernel

theorem closed : (searchMode 9341 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9341
