import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6869
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[142]? = some 6869 ∧
    ordinaryCells[142]? = some 0x4ed7076bb6d075ddeaf5ebd6fb401fdfd5d63076b758dd75aea37d7d5da0fada3adedef5dde2776ebd7b77bef7d5a31d06efdbef5d5b7db7db6b5b32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6869 0x4ed7076bb6d075ddeaf5ebd6fb401fdfd5d63076b758dd75aea37d7d5da0fada3adedef5dde2776ebd7b77bef7d5a31d06efdbef5d5b7db7db6b5b32 = true := by decide +kernel

theorem closed : (searchMode 6869 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6869
