import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5261
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[83]? = some 5261 ∧
    ordinaryCells[83]? = some 0x1d6fffb5b7af5deb00006ee8f7ddefb7dfa8fefeaed6ea0000da00d683b5f75dd757ffdab758ed0075bbdeffaffb5d76ba8da7bef476f5ef5debdfdef7fd8efefbfedff7ab41e8eb76b76b7ddbab5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5261 0x1d6fffb5b7af5deb00006ee8f7ddefb7dfa8fefeaed6ea0000da00d683b5f75dd757ffdab758ed0075bbdeffaffb5d76ba8da7bef476f5ef5debdfdef7fd8efefbfedff7ab41e8eb76b76b7ddbab5b2c = true := by decide +kernel

theorem closed : (searchMode 5261 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5261
