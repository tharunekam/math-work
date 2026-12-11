import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary19001
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[606]? = some 19001 ∧
    ordinaryCells[606]? = some 0x13d701da3f6b407eb5d0063b5a3a3befdad7afed001d1befb5d7d460ebafabd1baf5ff7fed46ef5af5f57683ada3b5bdbdebbbc77a8def7ab6dc1d6ef7f6ddeddef7d5a31f6ddaeadd32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 19001 0x13d701da3f6b407eb5d0063b5a3a3befdad7afed001d1befb5d7d460ebafabd1baf5ff7fed46ef5af5f57683ada3b5bdbdebbbc77a8def7ab6dc1d6ef7f6ddeddef7d5a31f6ddaeadd32 = true := by decide +kernel

theorem closed : (searchMode 19001 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary19001
