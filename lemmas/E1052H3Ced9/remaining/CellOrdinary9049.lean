import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9049
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[220]? = some 9049 ∧
    ordinaryCells[220]? = some 0x3fb6b8ed68ed76eef6d7f6f6fb6803ad1befb5d7d5bf5ff7fed5b63addd475b463a0ddd50c6ebaa6ebd6d6bb76e8db776baddefebfbfadbbbb7bdf56837476d77b6ead7d5f6d29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9049 0x3fb6b8ed68ed76eef6d7f6f6fb6803ad1befb5d7d5bf5ff7fed5b63addd475b463a0ddd50c6ebaa6ebd6d6bb76e8db776baddefebfbfadbbbb7bdf56837476d77b6ead7d5f6d29 = true := by decide +kernel

theorem closed : (searchMode 9049 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9049
