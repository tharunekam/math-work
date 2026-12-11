import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12281
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[340]? = some 12281 ∧
    ordinaryCells[340]? = some 0x3c1db7df563bdbfefabd5e0ffd5de8ed75fbaf56eed7f6a03ed75b71bd756dbb475b46dedef5ddefbdf57501bedb5f56ed29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12281 0x3c1db7df563bdbfefabd5e0ffd5de8ed75fbaf56eed7f6a03ed75b71bd756dbb475b46dedef5ddefbdf57501bedb5f56ed29 = true := by decide +kernel

theorem closed : (searchMode 12281 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12281
