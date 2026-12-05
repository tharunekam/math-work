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
import DensityConfigurations
import AcyclicConfigurations
import DecoratedConfigurations
import FewPairsConfigurations
import MatchingConfigurations
import NonuniformConfigurations
import VariableRange

/-!
The remaining cases of the original Erdős 19 statement after the verified numerical and
structural coloring criteria.
-/

namespace Erdos19Packing

/-- The uniform density criterion with the blocker count retained. -/
def DensityCovered {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n) : Prop :=
  ∃ r : ℕ, 0 < n ∧ 2 ≤ r ∧
    (∀ v ∈ C.sharedSet, (cliqueSupport C v).card = r) ∧
    ∀ t, n ≤ t → t ≤ r * ((n - r) / (r - 1)) →
      (C.sharedSet.card - 1 - t) * (r * r) <
        (2 * n - t) * (n + 1 - ((n - 1) / (r - 1) + (r - 1) * (r - 1)))

/-- Either the three-line obstruction or the second-moment density test may
apply at each of the permitted shared-vertex multiplicities. -/
def RankRangeCovered {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n) : Prop :=
  ∃ r R : ℕ, 2 ≤ r ∧
    (∀ v ∈ C.sharedSet, r ≤ (cliqueSupport C v).card ∧ (cliqueSupport C v).card ≤ R) ∧
    ∀ t, r ≤ t → t ≤ R → admissibleRank n C.sharedSet.card t

/-- A proof outside the numerical ranges, sparse pair forests and sparse cycle decorations suffices for the upstream
statement. This theorem assumes that remaining mathematical obligation. -/
theorem solution_of_remaining
    (finish : ∀ (V : Type) (n : ℕ) (C : Erdos19.EFLConfig V n),
      ¬ DensityCovered C → ¬ RankRangeCovered C → ¬ SparseAcyclicCovered C →
        ¬ SparseDecoratedCovered C → ¬ SparseFewPairsCovered C → ¬ SparseMatchingCovered C →
          C.graph.chromaticNumber = n) :
    type_of% @Erdos19.erdos_19 := by
  classical
  intro V n C
  by_cases dense : DensityCovered C
  · obtain ⟨r, hn, hr, uniform, cutoff⟩ := dense
    apply uniform_configuration_of_families C hr uniform
    intro K ranks linear small
    apply uniform_density_by_blocker_count K hn hr ranks linear
    intro t lo hi
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) (cutoff t lo hi)
  by_cases bounded : RankRangeCovered C
  · obtain ⟨r, R, hr, ranks, limit⟩ := bounded
    exact rankwise_density_chromaticNumber C hr ranks limit
  by_cases forest : SparseAcyclicCovered C
  · exact sparse_acyclic_chromaticNumber C forest
  by_cases decorated : SparseDecoratedCovered C
  · exact sparse_decorated_chromaticNumber C decorated
  by_cases few : SparseFewPairsCovered C
  · exact sparse_few_pairs_chromaticNumber C few
  by_cases matching : SparseMatchingCovered C
  · exact sparse_matching_chromaticNumber C matching
  exact finish V n C dense bounded forest decorated few matching

end Erdos19Packing
