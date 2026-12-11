import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9749
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[244]? = some 9749 ∧
    ordinaryCells[244]? = some 0x1e0000ed1bac6e8375a3efa83a831ab77abeabed41ad6faebaefdbb1bbef7fd4768e80c7abbd1b8ff7dff5f7fdd7db5ff7fdd5803afb501dff57b7b51b1b751beddeddf6efbddfffeffffbfffeab6dda3fbfabb777bddfeffbdff7efedad1b7b7bd777bef7d5a37db6b5b37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9749 0x1e0000ed1bac6e8375a3efa83a831ab77abeabed41ad6faebaefdbb1bbef7fd4768e80c7abbd1b8ff7dff5f7fdd7db5ff7fdd5803afb501dff57b7b51b1b751beddeddf6efbddfffeffffbfffeab6dda3fbfabb777bddfeffbdff7efedad1b7b7bd777bef7d5a37db6b5b37 = true := by decide +kernel

theorem closed : (searchMode 9749 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9749
