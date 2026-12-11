import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21401
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[705]? = some 21401 ∧
    ordinaryCells[705]? = some 0x78003afbeaebb5af57a3aeb5b75d6faffb56eb768e8ff7fd756f51b7b7bd777bef7d5a37db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21401 0x78003afbeaebb5af57a3aeb5b75d6faffb56eb768e8ff7fd756f51b7b7bd777bef7d5a37db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 21401 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21401
