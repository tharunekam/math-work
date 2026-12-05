import W34LateRecords

/-! # The remaining inequality for late-record extremal sets

The declared target only concerns regularized record maxima attained at
N ≥ 200K by maximum-cardinality strong B₃ sets in [1,N] with cardinality
cubed at least N. The record-maximizer reduction additionally supplies the
spread and Fourier separation hypotheses. A proof that the regularized
score is at most 1 + ε along arbitrarily late cutoffs gives the precise
upstream interval theorem. -/

namespace W34RootResearch

/-- The open coefficient-one upper bound on late-record maximizers. -/
private theorem late_upper : W34LateRecords.LateUpper := by
  sorry

theorem interval_root : type_of% @Erdos241.erdos_241 :=
  W34LateRecords.root_iff_lateUpper.mpr late_upper

end W34RootResearch
