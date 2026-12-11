import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary2953
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[11]? = some 2953 ∧
    ordinaryCells[11]? = some 0x3c7def406dfeffabbdf5756a19d75ffff7fffd56eb76800020078f6bfffeffffaeadfd46dedef5ddefbdf56803d7fffd6bffff51bfd6dd746fb6d6beaed2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 2953 0x3c7def406dfeffabbdf5756a19d75ffff7fffd56eb76800020078f6bfffeffffaeadfd46dedef5ddefbdf56803d7fffd6bffff51bfd6dd746fb6d6beaed2a = true := by decide +kernel

theorem closed : (searchMode 2953 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary2953
