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
import FiberRemaining
import DisjointStarters

/-!
A cyclic family of pairwise disjoint starters supplies a common coloring for
their translates, even when the supports have different cardinalities.
-/

namespace Erdos19Packing

/-- Every shared support is a translate of a member of one pairwise disjoint
family on a cyclically labeled set of indices. -/
def CyclicStarterCovered {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n) : Prop :=
  ∃ label : Fin n ≃ ZMod n, ∃ starters : Finset (Finset (ZMod n)),
    (∀ B ∈ starters, ∀ D ∈ starters, B ≠ D → Disjoint B D) ∧
    ∀ A ∈ sharedSupports C, ∃ g : ZMod n, ∃ B ∈ starters,
      ∀ x : Fin n, x ∈ A ↔ -g + label x ∈ B

/-- It suffices to color the configurations outside the twelve specified
criteria, including the disjoint-starter construction. -/
theorem solution_of_remaining_starter_cases
    (finish : ∀ (V : Type) (n : ℕ) (C : Erdos19.EFLConfig V n),
      ¬ DensityCovered C → ¬ RankRangeCovered C → ¬ SparseAcyclicCovered C →
      ¬ SparseDecoratedCovered C → ¬ SparseFewPairsCovered C → ¬ SparseMatchingCovered C →
      ¬ PairCountCovered C → ¬ TwoTransversalCovered C → ¬ MatchingCoverCovered C →
      ¬ PartnerCovered C → ¬ CyclicFiberCovered C → ¬ CyclicStarterCovered C →
      C.graph.chromaticNumber = n) : type_of% @Erdos19.erdos_19 := by
  apply solution_of_remaining_fiber_cases
  intro V n C dense ranks forest decorations few matching pairs transversals cover partners fibers
  by_cases h : CyclicStarterCovered C
  · obtain ⟨label, starters, apart, fit⟩ := h
    exact disjoint_starter_chromaticNumber C label starters apart fit
  exact finish V n C dense ranks forest decorations few matching pairs transversals cover partners fibers h

end Erdos19Packing
