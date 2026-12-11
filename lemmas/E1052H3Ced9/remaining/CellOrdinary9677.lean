import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9677
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[242]? = some 9677 ∧
    ordinaryCells[242]? = some 0x76b800000dd7b476d1befbea3aed76dda3d76fadbefbebead07d75a00e8eda3ed475baf47475f56fabfd7fdff7fdab75ff575775efad001f7d5b463dfbf7efdfebfffebabbb7d7bebdf5ebdbbddef7d5d4076bedb5f56ed2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9677 0x76b800000dd7b476d1befbea3aed76dda3d76fadbefbebead07d75a00e8eda3ed475baf47475f56fabfd7fdff7fdab75ff575775efad001f7d5b463dfbf7efdfebfffebabbb7d7bebdf5ebdbbddef7d5d4076bedb5f56ed2f = true := by decide +kernel

theorem closed : (searchMode 9677 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9677
