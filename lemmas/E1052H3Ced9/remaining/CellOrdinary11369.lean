import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11369
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[304]? = some 11369 ∧
    ordinaryCells[304]? = some 0x3ffffefffffabdffffff6bdf576bba0003a3aef5001da3a3aedef7abeaed001f6badbf5d5b6fb5efad1d6d1bfeff5eaeec1d7583beb7a00dd075d60efadebefb75efbed7ba3ba27bedf57d77df7dbd7f6bdebbbf7dbd777bad75bad7b6fbdef77bfd5a03b47af5f6fb6fab5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11369 0x3ffffefffffabdffffff6bdf576bba0003a3aef5001da3a3aedef7abeaed001f6badbf5d5b6fb5efad1d6d1bfeff5eaeec1d7583beb7a00dd075d60efadebefb75efbed7ba3ba27bedf57d77df7dbd7f6bdebbbf7dbd777bad75bad7b6fbdef77bfd5a03b47af5f6fb6fab5b29 = true := by decide +kernel

theorem closed : (searchMode 11369 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11369
