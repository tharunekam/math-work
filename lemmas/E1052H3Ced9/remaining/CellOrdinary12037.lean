import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12037
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[327]? = some 12037 ∧
    ordinaryCells[327]? = some 0x1b803afff7ffd477beaeebbffbffeb5a301ba3aeb4000007da8fb6d0007ad7f6d4006eb76db406368c1f568ffad6d7d57d5df6d07406f6a3f6b0e8defababf6bf5ffffff7fffffd56ebaf6bb68eaffff7fffd7fffdbb5f568ddabbb7b7aeef77bdf568ed7db6b5b33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12037 0x1b803afff7ffd477beaeebbffbffeb5a301ba3aeb4000007da8fb6d0007ad7f6d4006eb76db406368c1f568ffad6d7d57d5df6d07406f6a3f6b0e8defababf6bf5ffffff7fffffd56ebaf6bb68eaffff7fffd7fffdbb5f568ddabbb7b7aeef77bdf568ed7db6b5b33 = true := by decide +kernel

theorem closed : (searchMode 12037 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12037
