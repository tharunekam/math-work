import W34RecordPerturbation

/-! # The open coefficient-one inequality for late records

A late regularized record admits a spread, Fourier-separated extremal set.
Every binary shift fixing 1 and moving N left forces a collision of distinct
original triple sums at distance at most three. Every subset comprising at
least four-fifths of the labels also contains a pair of distinct triple sums
at that distance. The coefficient-one estimate on these sets would yield the
exact upstream interval theorem. -/

namespace W34RootResearch

/-- The remaining open asymptotic upper bound for these extremal sets. -/
private theorem marked_upper : W34RecordPerturbation.MarkedUpper := by
  sorry

theorem interval_root : type_of% @Erdos241.erdos_241 :=
  W34RecordPerturbation.root_iff_markedUpper.mpr marked_upper

end W34RootResearch
