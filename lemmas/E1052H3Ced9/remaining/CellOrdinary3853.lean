import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3853
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[37]? = some 3853 ∧
    ordinaryCells[37]? = some 0x3701f7d5debeadfaf5affb56c7da3bbadaeed7b776bdbaebfd5f7d7b5f6da3ada37dabbb777aeef77bdf568ed7db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3853 0x3701f7d5debeadfaf5affb56c7da3bbadaeed7b776bdbaebfd5f7d7b5f6da3ada37dabbb777aeef77bdf568ed7db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 3853 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3853
