import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6977
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[144]? = some 6977 ∧
    ordinaryCells[144]? = some 0x1b80eeffefffabefab5a19baffffffbfffffeab6fb5db475dada376aeedef5ddeef7bead1d7db6b5b2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6977 0x1b80eeffefffabefab5a19baffffffbfffffeab6fb5db475dada376aeedef5ddeef7bead1d7db6b5b2c = true := by decide +kernel

theorem closed : (searchMode 6977 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6977
