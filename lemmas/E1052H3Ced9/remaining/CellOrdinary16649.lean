import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16649
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[515]? = some 16649 ∧
    ordinaryCells[515]? = some 0x1dae000fb5daeb7d47f5f5ae8daf5d5f575d0006bfaf5d1baeb475da3aed76eddbaefa8000e7affabadf5addbaf475d6faf6ebaf6ebb5df5063aed6eafbd5ff57db6d00001bfa03fdff1feffabaebeaeea3b5f5b46fffb6aeeddbb7aeef77bdf568ed7db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16649 0x1dae000fb5daeb7d47f5f5ae8daf5d5f575d0006bfaf5d1baeb475da3aed76eddbaefa8000e7affabadf5addbaf475d6faf6ebaf6ebb5df5063aed6eafbd5ff57db6d00001bfa03fdff1feffabaebeaeea3b5f5b46fffb6aeeddbb7aeef77bdf568ed7db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 16649 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16649
