import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles5813
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[16]? = some 5813 ∧
    sixHolesCells[16]? = some 0x7f6d707dad76bbbf7ddff7ba00fbea0ed77b5baf5dafb5deaed6fbfba8c001ebba0ebfa3d6f80dff5df7dbbdf5dfeffbbb5758eaebad757d5d6ebbb41ef575bea307eae8fac7d6edad77fab5dbb7d6d63ed6dd5befebfb77bb7bdf5683b5ded7476d7db756beaed3a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 5813 0x7f6d707dad76bbbf7ddff7ba00fbea0ed77b5baf5dafb5deaed6fbfba8c001ebba0ebfa3d6f80dff5df7dbbdf5dfeffbbb5758eaebad757d5d6ebbb41ef575bea307eae8fac7d6edad77fab5dbb7d6d63ed6dd5befebfb77bb7bdf5683b5ded7476d7db756beaed3a = true := by decide +kernel

theorem closed : (searchMode 5813 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles5813
