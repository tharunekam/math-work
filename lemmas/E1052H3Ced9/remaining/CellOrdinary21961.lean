import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21961
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[732]? = some 21961 ∧
    ordinaryCells[732]? = some 0x1fffdb6fffffb6daddd0007feb75683ed7fbeffaa27b5aed5da03efabb5b75d75d6bfed5b6ed1d6d1b7b1d7d77bea0031d7d77beaf6ef6e83ddaeb6df5d7776f5fdaf6f7debbbdd75edbefdeef7fab406fb5b6df6fb6fab5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21961 0x1fffdb6fffffb6daddd0007feb75683ed7fbeffaa27b5aed5da03efabb5b75d75d6bfed5b6ed1d6d1b7b1d7d77bea0031d7d77beaf6ef6e83ddaeb6df5d7776f5fdaf6f7debbbdd75edbefdeef7fab406fb5b6df6fb6fab5b2c = true := by decide +kernel

theorem closed : (searchMode 21961 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21961
