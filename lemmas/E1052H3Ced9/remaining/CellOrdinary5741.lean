import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5741
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[95]? = some 5741 ∧
    ordinaryCells[95]? = some 0x78fa03ed75b7af5d5badda3a027bfeeff6ffbd5b46dedef5ddefbdf568ed6c6fb6d6beaed2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5741 0x78fa03ed75b7af5d5badda3a027bfeeff6ffbd5b46dedef5ddefbdf568ed6c6fb6d6beaed2a = true := by decide +kernel

theorem closed : (searchMode 5741 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5741
