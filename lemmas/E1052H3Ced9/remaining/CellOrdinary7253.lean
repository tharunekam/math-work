import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7253
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[154]? = some 7253 ∧
    ordinaryCells[154]? = some 0x276b80ea033b5e80ef7f7fea8ebdeaeef5eb7da03ed75b77aeadb768eb68dbdbdebbbc701eaf406eed37aeef7defab460ed6bd6d7db7db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7253 0x276b80ea033b5e80ef7f7fea8ebdeaeef5eb7da03ed75b77aeadb768eb68dbdbdebbbc701eaf406eed37aeef7defab460ed6bd6d7db7db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 7253 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7253
