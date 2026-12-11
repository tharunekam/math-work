import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13241
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[381]? = some 13241 ∧
    ordinaryCells[381]? = some 0xfb5b075ebaf1bdef57d7defeff6fa803ed76dd5d6ebadb47ebabed6d75beb7aded0075d0075f5eb68dbaf76ffb5b7b7bd7bddbfedddadefbbdf57501b5db58fb5ff6dd5f56ed2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13241 0xfb5b075ebaf1bdef57d7defeff6fa803ed76dd5d6ebadb47ebabed6d75beb7aded0075d0075f5eb68dbaf76ffb5b7b7bd7bddbfedddadefbbdf57501b5db58fb5ff6dd5f56ed2b = true := by decide +kernel

theorem closed : (searchMode 13241 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13241
