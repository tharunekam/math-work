import PureNumericDefault

/-! Exact inherited H3 row; certificate and original table positions are unchanged. -/
namespace E1052H3Ced9.SixHoles16361
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[50]? = some 16361 ∧
    sixHolesCells[50]? = some 0x78003ed75d6c0076ba8f6debdaf6bebd75d7aeaddff57683aeb5db58dbdbdebbbddef7d5a37db6b5b37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 16361 0x78003ed75d6c0076ba8f6debdaf6bebd75d7aeaddff57683aeb5db58dbdbdebbbddef7d5a37db6b5b37 = true := by decide +kernel

theorem closed : (searchMode 16361 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.SixHoles16361
