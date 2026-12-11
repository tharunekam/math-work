import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12113
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[334]? = some 12113 ∧
    ordinaryCells[334]? = some 0x3b5c07deafffaafa03baeb5de6ebb77eed6effbfd4746edeaeb76f7b7deaffffb57fd5beb5d0750dd7fffffffdffffffff55daed7d5d7beb41eeff7fbfffeab76b68fabfebd5ddbefb7aeef77bdf568ed7db6b5b34 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12113 0x3b5c07deafffaafa03baeb5de6ebb77eed6effbfd4746edeaeb76f7b7deaffffb57fd5beb5d0750dd7fffffffdffffffff55daed7d5d7beb41eeff7fbfffeab76b68fabfebd5ddbefb7aeef77bdf568ed7db6b5b34 = true := by decide +kernel

theorem closed : (searchMode 12113 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12113
