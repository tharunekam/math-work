import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3089
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[14]? = some 3089 ∧
    ordinaryCells[14]? = some 0xf0006ebad8ebfbfabed7f7f5ad24f5daef7df7ffd7ffdab6377b7d68eb68df6f5776ef77aeef77bdf568ed7db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3089 0xf0006ebad8ebfbfabed7f7f5ad24f5daef7df7ffd7ffdab6377b7d68eb68df6f5776ef77aeef77bdf568ed7db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 3089 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3089
