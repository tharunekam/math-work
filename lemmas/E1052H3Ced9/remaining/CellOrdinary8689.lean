import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8689
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[205]? = some 8689 ∧
    ordinaryCells[205]? = some 0x3c7fd6bb5ef5edf6d01f7d5dad8c6ebd7dead7afaaffb56dbb475b46dedef5ddefbdf568fb58df6dad7d5f6d2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8689 0x3c7fd6bb5ef5edf6d01f7d5dad8c6ebd7dead7afaaffb56dbb475b46dedef5ddefbdf568fb58df6dad7d5f6d2b = true := by decide +kernel

theorem closed : (searchMode 8689 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8689
