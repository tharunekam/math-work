import RemainingCases
import MatchingCoverConfigurations

namespace Erdos19Packing

/-- It suffices to settle the remaining configurations after the two-transversal
and pair-count criteria, together with the preceding W64 cases. -/
theorem solution_of_remaining_transversal_cases
    (finish : ∀ (V : Type) (n : ℕ) (C : Erdos19.EFLConfig V n),
      ¬ DensityCovered C → ¬ RankRangeCovered C → ¬ SparseAcyclicCovered C →
      ¬ SparseDecoratedCovered C → ¬ SparseFewPairsCovered C → ¬ SparseMatchingCovered C →
      ¬ PairCountCovered C → ¬ TwoTransversalCovered C → ¬ MatchingCoverCovered C →
      C.graph.chromaticNumber = n) :
    type_of% @Erdos19.erdos_19 := by
  apply solution_of_remaining
  intro V n C dense ranks forest decorated few matching
  by_cases counts : PairCountCovered C
  · exact pair_count_chromaticNumber C counts
  by_cases transversals : TwoTransversalCovered C
  · exact two_transversal_chromaticNumber C transversals
  by_cases cover : MatchingCoverCovered C
  · exact matching_cover_chromaticNumber C cover
  exact finish V n C dense ranks forest decorated few matching counts transversals cover

end Erdos19Packing
