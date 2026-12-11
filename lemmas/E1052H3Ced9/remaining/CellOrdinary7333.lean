import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7333
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[157]? = some 7333 ∧
    ordinaryCells[157]? = some 0xf007df575b1e0375d6bab63ad76d75d6edbdb475b46ef5776ef77aeef77bdf568ed7db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7333 0xf007df575b1e0375d6bab63ad76d75d6edbdb475b46ef5776ef77aeef77bdf568ed7db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 7333 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7333
