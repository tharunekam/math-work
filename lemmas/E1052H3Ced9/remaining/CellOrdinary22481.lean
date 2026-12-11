import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22481
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[753]? = some 22481 ∧
    ordinaryCells[753]? = some 0x27d7dfa8dddaf5ddadeb701ebeb77defeda000ed0757f7f51dbab75fdb5fb57e8376b7b5fbffebab5d6ed1de8000204f1feffffaffbfffebabeaf6a36f6f7aeef07bda3dedfdedf6fbdf568c71b7daeadf6ddb5d5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22481 0x27d7dfa8dddaf5ddadeb701ebeb77defeda000ed0757f7f51dbab75fdb5fb57e8376b7b5fbffebab5d6ed1de8000204f1feffffaffbfffebabeaf6a36f6f7aeef07bda3dedfdedf6fbdf568c71b7daeadf6ddb5d5b2f = true := by decide +kernel

theorem closed : (searchMode 22481 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22481
