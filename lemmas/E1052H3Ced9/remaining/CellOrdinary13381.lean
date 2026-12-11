import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13381
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[385]? = some 13381 ∧
    ordinaryCells[385]? = some 0xdc01f6bac63f5d46fa000e8ed07af5d7d6beffabd0744f5ff577d5db7bb777d5db683ada3affffb6aeedef5ddeef7bead1d7db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13381 0xdc01f6bac63f5d46fa000e8ed07af5d7d6beffabd0744f5ff577d5db7bb777d5db683ada3affffb6aeedef5ddeef7bead1d7db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 13381 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13381
