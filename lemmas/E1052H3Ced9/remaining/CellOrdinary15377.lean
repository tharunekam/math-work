import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15377
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[467]? = some 15377 ∧
    ordinaryCells[467]? = some 0x3ed6c1d775d60875c6f5ef57b5ef7af7aebfbfda80fb5d6dfaeadb6ebd1f7df6edf5f47bebaebed5b7b4776edbbd7f7f5751d6d1b7ddbaebebeb5fd58ed7bdebdeedff6efbeef7d5d401d74defa8fb5ff6dd5f56ed2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15377 0x3ed6c1d775d60875c6f5ef57b5ef7af7aebfbfda80fb5d6dfaeadb6ebd1f7df6edf5f47bebaebed5b7b4776edbbd7f7f5751d6d1b7ddbaebebeb5fd58ed7bdebdeedff6efbeef7d5d401d74defa8fb5ff6dd5f56ed2c = true := by decide +kernel

theorem closed : (searchMode 15377 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15377
