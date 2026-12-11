import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9029
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[218]? = some 9029 ∧
    ordinaryCells[218]? = some 0x780003bea003afb5d751e377f57b501ba00daefabbaed5b7d7defa803001d1bea8eeb6b5beaeea8fbeaed6ea0eaed5f6bed6bfed5aeb7680fabeafd5e8f5feffabaf6d751b7b7bd777bef7d5a37db6b5b37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9029 0x780003bea003afb5d751e377f57b501ba00daefabbaed5b7d7defa803001d1bea8eeb6b5beaeea8fbeaed6ea0eaed5f6bed6bfed5aeb7680fabeafd5e8f5feffabaf6d751b7b7bd777bef7d5a37db6b5b37 = true := by decide +kernel

theorem closed : (searchMode 9029 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9029
