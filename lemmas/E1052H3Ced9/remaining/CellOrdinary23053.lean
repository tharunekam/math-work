import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23053
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[773]? = some 23053 ∧
    ordinaryCells[773]? = some 0x3c001f680f7bfad75b076b1b7ad75637fd5db41d75a0dbdbdebbbddef7d5a37db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23053 0x3c001f680f7bfad75b076b1b7ad75637fd5db41d75a0dbdbdebbbddef7d5a37db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 23053 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23053
