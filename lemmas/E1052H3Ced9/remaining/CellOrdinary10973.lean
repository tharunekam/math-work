import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10973
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[288]? = some 10973 ∧
    ordinaryCells[288]? = some 0x76b8dbbb400076f7d47df576b6803b6803b68fa3ebd6bebad7fdab75baf7d68dfeffaebaed68dff5eaeedf7df5ebbbddef7d5d4076bedb5f56ed2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10973 0x76b8dbbb400076f7d47df576b6803b6803b68fa3ebd6bebad7fdab75baf7d68dfeffaebaed68dff5eaeedf7df5ebbbddef7d5d4076bedb5f56ed2b = true := by decide +kernel

theorem closed : (searchMode 10973 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10973
