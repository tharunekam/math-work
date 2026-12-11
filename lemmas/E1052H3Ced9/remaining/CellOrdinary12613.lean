import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12613
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[355]? = some 12613 ∧
    ordinaryCells[355]? = some 0x76b800fbeaed6c063aebad7fdab75ebeaed77683ada3b41f57d5bdd5f7e03b6bedb53dafbfd5d5dbb7dac04f7d6ef7f5fdbbddbdefab476d7db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12613 0x76b800fbeaed6c063aebad7fdab75ebeaed77683ada3b41f57d5bdd5f7e03b6bedb53dafbfd5d5dbb7dac04f7d6ef7f5fdbbddbdefab476d7db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 12613 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12613
