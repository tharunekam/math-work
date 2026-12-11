import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23189
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[776]? = some 23189 ∧
    ordinaryCells[776]? = some 0x780fbeaeb7f56ebd7fdabfabadda03deae809effbfedff7ab7f51b7b7bd777bef7d5a37db6b5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23189 0x780fbeaeb7f56ebd7fdabfabadda03deae809effbfedff7ab7f51b7b7bd777bef7d5a37db6b5b2b = true := by decide +kernel

theorem closed : (searchMode 23189 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23189
