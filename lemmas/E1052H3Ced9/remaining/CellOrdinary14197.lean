import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14197
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[422]? = some 14197 ∧
    ordinaryCells[422]? = some 0x3debd7d63e800eb7df575d180ffabeaebbd180dd75afb751bebeaefbaed768ffad075b475bd7bef475ddaf6f5ef5debdf7bfeddb5bbfbeffb7fdead1d8fabd75efbb756beaed2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14197 0x3debd7d63e800eb7df575d180ffabeaebbd180dd75afb751bebeaefbaed768ffad075b475bd7bef475ddaf6f5ef5debdf7bfeddb5bbfbeffb7fdead1d8fabd75efbb756beaed2e = true := by decide +kernel

theorem closed : (searchMode 14197 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14197
