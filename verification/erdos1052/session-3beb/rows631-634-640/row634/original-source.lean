import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary2833
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[7]? = some 2833 ∧
    ordinaryCells[7]? = some 0x78000e360ed7eb6d77f7dff50006f41dbbaba3eb475fd1dbda275e803b5aed6776beffaef7fd75df7d77ba3adf5bb7bbdf57d5f7f75074075d075db7fd5d6bfeffffbffff55deeaeb7683bfd7feb7df7feff5ffff7fffdbfffebd5bbadf51b7b7bd777bef7d5a37db6b5b33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 2833 0x78000e360ed7eb6d77f7dff50006f41dbbaba3eb475fd1dbda275e803b5aed6776beffaef7fd75df7d77ba3adf5bb7bbdf57d5f7f75074075d075db7fd5d6bfeffffbffff55deeaeb7683bfd7feb7df7feff5ffff7fffdbfffebd5bbadf51b7b7bd777bef7d5a37db6b5b33 = true := by decide +kernel

theorem closed : (searchMode 2833 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary2833
