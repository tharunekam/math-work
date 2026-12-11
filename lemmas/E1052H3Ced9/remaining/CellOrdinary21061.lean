import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21061
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[691]? = some 21061 ∧
    ordinaryCells[691]? = some 0x1fdfddafb5803ebadf7df56bb5dd7d583f5ff7fdff6adb07475d74768dbd477ab6ebdaebebbd7d5f56ed01f6b68d8fbf6b5f7fffadbbfeb6dbfed741d1d77d5f5b7beeb6f7aeefbfbbfb6fffbfdbec06deb6b7afabab777bbdf56831bdfab768dbbb7edbab5b37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21061 0x1fdfddafb5803ebadf7df56bb5dd7d583f5ff7fdff6adb07475d74768dbd477ab6ebdaebebbd7d5f56ed01f6b68d8fbf6b5f7fffadbbfeb6dbfed741d1d77d5f5b7beeb6f7aeefbfbbfb6fffbfdbec06deb6b7afabab777bbdf56831bdfab768dbbb7edbab5b37 = true := by decide +kernel

theorem closed : (searchMode 21061 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21061
