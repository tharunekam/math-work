import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8597
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[199]? = some 8597 ∧
    ordinaryCells[199]? = some 0x1dae003efabb5b7ded77b5affb56d8eaeafa00000c00018ffbfeab7d7beb475d6d18ebfbff7feffdaffaeaeedf7fdaf7d7af6ef77bdf568ed7db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8597 0x1dae003efabb5b7ded77b5affb56d8eaeafa00000c00018ffbfeab7d7beb475d6d18ebfbff7feffdaffaeaeedf7fdaf7d7af6ef77bdf568ed7db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 8597 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8597
