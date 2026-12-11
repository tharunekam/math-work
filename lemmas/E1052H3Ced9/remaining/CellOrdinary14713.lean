import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14713
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[442]? = some 14713 ∧
    ordinaryCells[442]? = some 0x4ed71ff5dbb77bd6bdada03ba3add7aeffaa9ed75ddebd6fb401d1da9ed1ff5b5f7d4746fafb5daed6febeb5d7fbfebfed5b6ed1deb5a36f6f7aeef1c4eed6d18e3adbd7a9f475baeb75baeb5ed6d7769b6f5ddefbdf568c06b1b75b5f6f76f7d7a8f7ad6ed5ed7db7db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14713 0x4ed71ff5dbb77bd6bdada03ba3add7aeffaa9ed75ddebd6fb401d1da9ed1ff5b5f7d4746fafb5daed6febeb5d7fbfebfed5b6ed1deb5a36f6f7aeef1c4eed6d18e3adbd7a9f475baeb75baeb5ed6d7769b6f5ddefbdf568c06b1b75b5f6f76f7d7a8f7ad6ed5ed7db7db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 14713 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14713
