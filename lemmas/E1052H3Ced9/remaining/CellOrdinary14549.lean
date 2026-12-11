import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14549
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[434]? = some 14549 ∧
    ordinaryCells[434]? = some 0xed70001fff7ffd5f51bb76edbfabb5d418eb5b5b7fffffdffffff547d4001d13dff7fdff51baf5ddbbaf6fabbaddd7d5dfd68c1faffffbfffeffffb576bbdf56ebfeafaf7d68000024fa27d1ed7d5d7daeb41ba3741e8e3bb1ddbbfd58fabffebd5ddbefb7aeef77bdf568ed7db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14549 0xed70001fff7ffd5f51bb76edbfabb5d418eb5b5b7fffffdffffff547d4001d13dff7fdff51baf5ddbbaf6fabbaddd7d5dfd68c1faffffbfffeffffb576bbdf56ebfeafaf7d68000024fa27d1ed7d5d7daeb41ba3741e8e3bb1ddbbfd58fabffebd5ddbefb7aeef77bdf568ed7db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 14549 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14549
