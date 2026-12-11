import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary6173
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[111]? = some 6173 ∧
    ordinaryCells[111]? = some 0x78fa003a376bed077d6ebaeebaebbadf5d683ad7fbfebaf7d756dbb477affab46dedef5ddefbdf568ec6fb6d6beaed30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 6173 0x78fa003a376bed077d6ebaeebaebbadf5d683ad7fbfebaf7d756dbb477affab46dedef5ddefbdf568ec6fb6d6beaed30 = true := by decide +kernel

theorem closed : (searchMode 6173 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary6173
