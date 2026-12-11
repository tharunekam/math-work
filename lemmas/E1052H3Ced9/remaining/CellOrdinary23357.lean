import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23357
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[784]? = some 23357 ∧
    ordinaryCells[784]? = some 0x9ef5ae0003eadbbb76deafeaf7fd5bebf6a3f6af57f7fb6800fbeaed6c06375d6bab75ebeaed075b476babdbdebbbc1fb475ebd6fef6fb77bdf568ddadf6c4e8da3aeaed6db5d5b27 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23357 0x9ef5ae0003eadbbb76deafeaf7fd5bebf6a3f6af57f7fb6800fbeaed6c06375d6bab75ebeaed075b476babdbdebbbc1fb475ebd6fef6fb77bdf568ddadf6c4e8da3aeaed6db5d5b27 = true := by decide +kernel

theorem closed : (searchMode 23357 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23357
