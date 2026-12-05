import W34CanonicalLower
import W34DensityLimit

/-! # The coefficient-one cubic bound is equivalent to the upstream Erdős 241 statement

The first import is the unmodified proof of the lower-bound variant from canonical
commit 376d9f4680c31697433c5452c268a9c3feadc85c, Git blob
38dbff67cd4b942e4701b62ae5c4d418c9a4eeed. Its source and transitive axiom
audit are pinned by the worker development checker.
-/

namespace W34VerifiedLowerBridge

theorem root_iff_cubic_upper :
    (type_of% @Erdos241.erdos_241) ↔ W34IntervalRoot.UniformCubicUpper :=
  W34IntervalRoot.root_iff_uniform_upper OMA.solution

theorem root_iff_density_limits :
    (type_of% @Erdos241.erdos_241) ↔ W34DensityLimit.LimitsAtMostOne :=
  root_iff_cubic_upper.trans W34DensityLimit.uniform_upper_iff_limits

end W34VerifiedLowerBridge
