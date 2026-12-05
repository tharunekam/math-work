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
import TranslationConfigurations
import TransversalRemaining

/-!
Remove configurations covered by common internal partners from the residual
obligation for the registered graph-coloring statement.
-/

namespace Erdos19Packing

/-- The n partner maps exchange all possible pairs of distinct indices. Each
larger support is internally paired by one of the maps. -/
def PartnerCovered {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n) : Prop :=
  ∃ mate : Fin n → Fin n → Fin n,
    (∀ u v : Fin n, u ≠ v → ∃ k : Fin n, mate k u = v ∧ mate k v = u) ∧
    ∀ A ∈ sharedSupports C, 3 ≤ A.card →
      ∃ k : Fin n, ∀ x ∈ A, mate k x ∈ A ∧ mate k x ≠ x

/-- The only remaining hypothesis concerns configurations outside all ten
specified incidence and coloring criteria. -/
theorem solution_of_remaining_partner_cases
    (finish : ∀ (V : Type) (n : ℕ) (C : Erdos19.EFLConfig V n),
      ¬ DensityCovered C → ¬ RankRangeCovered C → ¬ SparseAcyclicCovered C →
      ¬ SparseDecoratedCovered C → ¬ SparseFewPairsCovered C → ¬ SparseMatchingCovered C →
      ¬ PairCountCovered C → ¬ TwoTransversalCovered C → ¬ MatchingCoverCovered C →
      ¬ PartnerCovered C → C.graph.chromaticNumber = n) :
    type_of% @Erdos19.erdos_19 := by
  apply solution_of_remaining_transversal_cases
  intro V n C dense ranks forest decorations few matching pairs transversals cover
  by_cases h : PartnerCovered C
  · obtain ⟨mate,swaps,blocks⟩ := h
    exact matching_factor_chromaticNumber C mate swaps blocks
  exact finish V n C dense ranks forest decorations few matching pairs transversals cover h

end Erdos19Packing
