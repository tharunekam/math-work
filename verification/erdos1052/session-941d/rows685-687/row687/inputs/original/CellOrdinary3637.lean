import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3637
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[32]? = some 3637 ∧
    ordinaryCells[32]? = some 0x7800eb8313d10ebad1d13dff7fdff51ebbaef7d47dabaf5deedefaffbfeffb7defab50ceba03a0dd600c7589278ffff1fffeffffa03a3aeb75feebfdff5ffff7fffdffff7fffd56eb7683dffff57fffdbbb40013ba7ef401dee9ddef4777bf7fbfffea0273efaffffbfffebfffeddaffffaff7fd5fb51b7b7bd777bef7d5a37db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3637 0x7800eb8313d10ebad1d13dff7fdff51ebbaef7d47dabaf5deedefaffbfeffb7defab50ceba03a0dd600c7589278ffff1fffeffffa03a3aeb75feebfdff5ffff7fffdffff7fffd56eb7683dffff57fffdbbb40013ba7ef401dee9ddef4777bf7fbfffea0273efaffffbfffebfffeddaffffaff7fd5fb51b7b7bd777bef7d5a37db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 3637 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3637
