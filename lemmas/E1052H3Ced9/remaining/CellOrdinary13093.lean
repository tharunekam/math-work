import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13093
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[377]? = some 13093 ∧
    ordinaryCells[377]? = some 0x4f7bdb5c007d68eb5ed01d747dd6d1b6ed1bbaf6bfbfdfef680fb5d6dfaeadb768eb68dbdbdebbbc400ff5d18c6dff683a3addbdededd7fdbedf7bead180eada003aebdabb13ad6ebd7db1fd7beb6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13093 0x4f7bdb5c007d68eb5ed01d747dd6d1b6ed1bbaf6bfbfdfef680fb5d6dfaeadb768eb68dbdbdebbbc400ff5d18c6dff683a3addbdededd7fdbedf7bead180eada003aebdabb13ad6ebd7db1fd7beb6b5b28 = true := by decide +kernel

theorem closed : (searchMode 13093 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13093
