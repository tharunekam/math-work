import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10253
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[260]? = some 10253 ∧
    ordinaryCells[260]? = some 0x1dae00003efabd1dda03b44ebbaff7da3d1ebaebb7bafaba803f5ffff7fffdd5d5d6ebdf5a09f56ff4000740075d6ed7fffbfed7dafefeb5d46fbfd7abbb7df7d7af6ef77bdf57fda80ed7db6bef56ed2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10253 0x1dae00003efabd1dda03b44ebbaff7da3d1ebaebb7bafaba803f5ffff7fffdd5d5d6ebdf5a09f56ff4000740075d6ed7fffbfed7dafefeb5d46fbfd7abbb7df7d7af6ef77bdf57fda80ed7db6bef56ed2e = true := by decide +kernel

theorem closed : (searchMode 10253 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10253
