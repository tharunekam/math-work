import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4729
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[63]? = some 4729 ∧
    ordinaryCells[63]? = some 0x76b8000000ec768de83eb46fbed1baedd7d5d4006375d6bfeffbababac76bb777ad0013c7deaffd0006206dff7fdafbeafefefefeb5d463ac76db76f76a87adb5ebbedb53b7abb7dfebfedd5ddbb783af5bebdf77d6b75bbbebd7b77bbdefabed4076bedb5f56ed2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4729 0x76b8000000ec768de83eb46fbed1baedd7d5d4006375d6bfeffbababac76bb777ad0013c7deaffd0006206dff7fdafbeafefefefeb5d463ac76db76f76a87adb5ebbedb53b7abb7dfebfedd5ddbb783af5bebdf77d6b75bbbebd7b77bbdefabed4076bedb5f56ed2c = true := by decide +kernel

theorem closed : (searchMode 4729 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4729
