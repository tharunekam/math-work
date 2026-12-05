import W34SeparatedRoot

/-! # Exact interval statement and the remaining Fourier-separated case

The verified reduction shows that the missing upper bound need only be proved
for sets whose exponential sum stays uniformly below their cardinality
outside the arc of radius 1/(12N) about the integers. The loss in the
normalized Fourier bound is (1/648)^2. The remaining assertion asks for
cubic density at most 1 asymptotically on this subclass.

This research file contains the outstanding conjectural step and is excluded
from the verified development and submission.
-/

namespace W34RootResearch

private theorem separated_upper : W34SeparatedRoot.SeparatedUpper := by
  sorry

theorem interval_root : type_of% @Erdos241.erdos_241 :=
  W34SeparatedRoot.root_iff_separatedUpper.mpr separated_upper

end W34RootResearch
