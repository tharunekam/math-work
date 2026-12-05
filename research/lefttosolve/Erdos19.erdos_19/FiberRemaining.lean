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
import PartnerRemaining
import ProductFiberConfigurations

/-!
Configurations admitting a nontrivial cyclic product decomposition can also
be excluded from the residual coloring problem.
-/

namespace Erdos19Packing

/-- The clique indices can be partitioned into equal smaller groups. Each large
support lies inside one group, whose internal supports admit a local coloring. -/
def CyclicFiberCovered {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n) : Prop :=
  ∃ p q : ℕ, 2 ≤ p ∧ 2 ≤ q ∧ ∃ label : Fin n ≃ ZMod p × ZMod q,
    (∀ A ∈ sharedSupports C, 3 ≤ A.card → ∃ i : ZMod p, ∀ x ∈ A, (label x).1 = i) ∧
    ∃ inside : ZMod p → Finset (Fin n) → ZMod q,
      ∀ i (A) (_ : A ∈ sharedSupports C) (B) (_ : B ∈ sharedSupports C),
        A ≠ B → (∀ x ∈ A, (label x).1 = i) → (∀ y ∈ B, (label y).1 = i) →
        (A ∩ B).Nonempty → inside i A ≠ inside i B

/-- The root follows from resolving the configurations left by the eleven
verified criteria, including decompositions into smaller internal colorings. -/
theorem solution_of_remaining_fiber_cases
    (finish : ∀ (V : Type) (n : ℕ) (C : Erdos19.EFLConfig V n),
      ¬ DensityCovered C → ¬ RankRangeCovered C → ¬ SparseAcyclicCovered C →
      ¬ SparseDecoratedCovered C → ¬ SparseFewPairsCovered C → ¬ SparseMatchingCovered C →
      ¬ PairCountCovered C → ¬ TwoTransversalCovered C → ¬ MatchingCoverCovered C →
      ¬ PartnerCovered C → ¬ CyclicFiberCovered C → C.graph.chromaticNumber = n) :
    type_of% @Erdos19.erdos_19 := by
  apply solution_of_remaining_partner_cases
  intro V n C dense ranks forest decorations few matching pairs transversals cover partners
  by_cases h : CyclicFiberCovered C
  · obtain ⟨p,q,_,_,label,large,inside,proper⟩ := h
    exact product_fiber_chromaticNumber C label large inside proper
  exact finish V n C dense ranks forest decorations few matching pairs transversals cover partners h

end Erdos19Packing
