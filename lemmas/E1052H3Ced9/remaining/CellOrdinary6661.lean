import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6661
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[131]? = some 6661 ∧
    ordinaryCells[131]? = some 0x3b5c01e89e8eb7dd6f5d0006837ebfeade83ed5bb77a3ea36f5d77fad7fdbeb40004f7d7fda8f57daeebefbedadbadaf58fa89e3d7dad4f6b5effaeadb75eda3feffdbeebead1bfebd5ddbefb7aeef77bdf568ed7db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6661 0x3b5c01e89e8eb7dd6f5d0006837ebfeade83ed5bb77a3ea36f5d77fad7fdbeb40004f7d7fda8f57daeebefbedadbadaf58fa89e3d7dad4f6b5effaeadb75eda3feffdbeebead1bfebd5ddbefb7aeef77bdf568ed7db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 6661 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6661
