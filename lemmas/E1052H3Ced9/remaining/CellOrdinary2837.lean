import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary2837
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[8]? = some 2837 ∧
    ordinaryCells[8]? = some 0x76b8003bdfb57d077fbfeaed756fb76d7fffdffff55b7fd5debdf5a00fbed7aa3ada37dfffebd5ddbefaf7d7af6ef77bdf568ed7db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 2837 0x76b8003bdfb57d077fbfeaed756fb76d7fffdffff55b7fd5debdf5a00fbed7aa3ada37dfffebd5ddbefaf7d7af6ef77bdf568ed7db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 2837 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary2837
