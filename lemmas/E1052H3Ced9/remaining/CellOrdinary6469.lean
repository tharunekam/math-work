import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6469
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[124]? = some 6469 ∧
    ordinaryCells[124]? = some 0x1e00ebfdff57df5edf5756e037d0777d6bfffeffffaad8df7d68ed6d1beaeedf77aeef77bdf568ed7db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6469 0x1e00ebfdff57df5edf5756e037d0777d6bfffeffffaad8df7d68ed6d1beaeedf77aeef77bdf568ed7db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 6469 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6469
