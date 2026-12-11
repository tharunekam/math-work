import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6581
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[129]? = some 6581 ∧
    ordinaryCells[129]? = some 0x3701dbed75f6b7ebaebdf6eadbb5be3eb5d63db5f5f5adbb7dafbdedb475b46fb5776fb77aeef77bdf568ed7db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6581 0x3701dbed75f6b7ebaebdf6eadbb5be3eb5d63db5f5f5adbb7dafbdedb475b46fb5776fb77aeef77bdf568ed7db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 6581 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6581
