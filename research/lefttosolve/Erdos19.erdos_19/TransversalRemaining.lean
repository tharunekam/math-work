/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import RemainingCases
import MatchingCoverConfigurations

/-!
Reduction of the chromatic-number problem to configurations outside the verified pair-coloring criteria.
-/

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
