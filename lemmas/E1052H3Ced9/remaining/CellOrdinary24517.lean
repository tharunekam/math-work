import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24517
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[832]? = some 24517 ∧
    ordinaryCells[832]? = some 0x1ef6bed600027b5bafa8f06ffabbd01d776bafdefed01f7d5f6d6dfb56d6c6dd5ff6adb7fdbab6dda03ada36fbdb5eedff6ba3d7db7dedbaf7af7bb7fdbedf56fad6db5b756defbbdf575006daf6baff6dd5f56ed2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24517 0x1ef6bed600027b5bafa8f06ffabbd01d776bafdefed01f7d5f6d6dfb56d6c6dd5ff6adb7fdbab6dda03ada36fbdb5eedff6ba3d7db7dedbaf7af7bb7fdbedf56fad6db5b756defbbdf575006daf6baff6dd5f56ed2f = true := by decide +kernel

theorem closed : (searchMode 24517 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24517
