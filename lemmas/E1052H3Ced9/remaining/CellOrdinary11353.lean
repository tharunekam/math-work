import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11353
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[303]? = some 11353 ∧
    ordinaryCells[303]? = some 0x43fb1dda777bd7afdfaafef56f5b80f5dbf7bfb680e80e8363777eafbeafedaed6b3bb1ddb50efabfd5d5effbeffaebaf7fdf7fd75f6bedebfed5ba3edade36faebedf6d6f6bb6d1f47ac6eb7d6f5ff6ffaeaffabd46eaeedef5dde0f7b47aebaeb7f7b7dbbdefab463bb7dbbeadf6ddb5d5b33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11353 0x43fb1dda777bd7afdfaafef56f5b80f5dbf7bfb680e80e8363777eafbeafedaed6b3bb1ddb50efabfd5d5effbeffaebaf7fdf7fd75f6bedebfed5ba3edade36faebedf6d6f6bb6d1f47ac6eb7d6f5ff6ffaeaffabd46eaeedef5dde0f7b47aebaeb7f7b7dbbdefab463bb7dbbeadf6ddb5d5b33 = true := by decide +kernel

theorem closed : (searchMode 11353 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11353
