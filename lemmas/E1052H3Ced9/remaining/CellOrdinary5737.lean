import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5737
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[94]? = some 5737 ∧
    ordinaryCells[94]? = some 0x3c007da00eba836b7dfd7f6aeb7fad1ed5ebabb5d1a3af6df5a003a0e8dd06f7bb1d7bebbbd777bc04f7fd5df5ff5bafad1f57dbdbdabbb76f77aeef77bdf568ed7db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5737 0x3c007da00eba836b7dfd7f6aeb7fad1ed5ebabb5d1a3af6df5a003a0e8dd06f7bb1d7bebbbd777bc04f7fd5df5ff5bafad1f57dbdbdabbb76f77aeef77bdf568ed7db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 5737 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5737
