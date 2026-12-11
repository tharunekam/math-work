import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11681
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[314]? = some 11681 ∧
    ordinaryCells[314]? = some 0x3ded7dac77bdffeaffab1df51803efbab75f57d5deae83abdfda003eadbe83ed75b7fdff75637aeadbfea3db4001f5f57ad1d6d1babeff5af76ffb5ebfeb7dfeb6f7af7bb7fdbec7beef7d5d407d5bd5ed6ff6dd5f56ed2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11681 0x3ded7dac77bdffeaffab1df51803efbab75f57d5deae83abdfda003eadbe83ed75b7fdff75637aeadbfea3db4001f5f57ad1d6d1babeff5af76ffb5ebfeb7dfeb6f7af7bb7fdbec7beef7d5d407d5bd5ed6ff6dd5f56ed2c = true := by decide +kernel

theorem closed : (searchMode 11681 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11681
