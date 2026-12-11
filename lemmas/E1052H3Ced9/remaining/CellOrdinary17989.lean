import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary17989
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[563]? = some 17989 ∧
    ordinaryCells[563]? = some 0x1ef6bed600003ba8d757befaa18daefaddafab07d75affbfeffb56dff51f5aeda0003fbfab68dd5d13af6f6adddbfed1d76bed6bfd443eb41db475d5deadd5b76b6f5f6d7bd7bddedd7fdbec6bbeef7d5f6a00f6bb6bfdf5babeaeaed2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 17989 0x1ef6bed600003ba8d757befaa18daefaddafab07d75affbfeffb56dff51f5aeda0003fbfab68dd5d13af6f6adddbfed1d76bed6bfd443eb41db475d5deadd5b76b6f5f6d7bd7bddedd7fdbec6bbeef7d5f6a00f6bb6bfdf5babeaeaed2b = true := by decide +kernel

theorem closed : (searchMode 17989 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary17989
