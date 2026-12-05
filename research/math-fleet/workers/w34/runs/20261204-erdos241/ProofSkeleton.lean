import W34VerifiedLowerBridge

/-! # Research proof of the exact interval statement

The checker has verified the canonical lower-bound proof and both directions
of the reduction below. The remaining claim bounds the cubic densities of
arbitrary convergent sequences of integer B3 sets in expanding intervals.
This file is excluded from the verified development and from submission.
-/

namespace W34RootResearch

private theorem cubic_density_limit_le_one : W34DensityLimit.LimitsAtMostOne := by
  sorry

theorem interval_root : type_of% @Erdos241.erdos_241 :=
  W34VerifiedLowerBridge.root_iff_density_limits.mpr cubic_density_limit_le_one

end W34RootResearch
