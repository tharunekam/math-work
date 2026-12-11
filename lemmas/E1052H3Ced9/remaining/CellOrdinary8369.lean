import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8369
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[194]? = some 8369 ∧
    ordinaryCells[194]? = some 0x76b800fbeaed603ebeb7d58db56bfb5f6b5ff6afb5ebeaff5ad76bea3aeb6bb5efad01bfdf57fbfeaeb68fa8dddfbf7ed6eaeedf7daf7d7af6ef77bdf568ed7db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8369 0x76b800fbeaed603ebeb7d58db56bfb5f6b5ff6afb5ebeaff5ad76bea3aeb6bb5efad01bfdf57fbfeaeb68fa8dddfbf7ed6eaeedf7daf7d7af6ef77bdf568ed7db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 8369 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8369
