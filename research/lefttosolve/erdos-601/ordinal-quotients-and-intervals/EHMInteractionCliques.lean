import RegularCliqueExtensions
import RowInteraction

/-! # Cliques between rows at the Erdős–Hajnal–Milner boundary -/

namespace OrdinalRay

open Set Cardinal Ordinal SimpleGraph
open scoped Cardinal

/-- Any counterexample at the EHM boundary forces much more than a ray in
the interaction graph. In every uncountable family of large rows there is a
countable clique whose first n vertices have uncountably many common neighbors
in that same family, for every n. -/
theorem common_neighbors_in_ehm_interaction_clique {I V : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder V] [WellFoundedLT V] (G : SimpleGraph (I ×ₗ V)) (rayless : ¬ HasRay G)
    (largeRows : (ω_ 1) ^ (ω + 1) ≤ typeLT V)
    (noFull : (ω_ 1) ^ (ω + 2 : Ordinal.{0}) ∉ independentSpectrum G)
    (J : Set I) (uncountable : ℵ₁ ≤ #J) :
    ∃ f : ℕ → I, Function.Injective f ∧ (∀ i, f i ∈ J) ∧
      (∀ i j, i < j → (rowInteraction G).Adj (f i) (f j)) ∧
      ∀ n, ℵ₁ ≤ #({y ∈ J | ∀ i, i < n → (rowInteraction G).Adj (f i) y} : Set I) := by
  apply countable_clique_with_full_common_neighborhoods Cardinal.isRegular_aleph_one _ J uncountable
  intro S _ big ind
  apply no_omega_one_independent_rows_at_ehm G rayless largeRows noFull
  have le : (ω_ 1 : Ordinal.{0}) ≤ typeLT S := by
    rw [← Cardinal.ord_aleph]
    exact Cardinal.ord_le.mpr (by simpa only [Ordinal.card_type] using big)
  obtain ⟨T,_,free,size⟩ := independent_subset_of_smaller_type (rowInteraction G) ind le
  exact ⟨T,free,size⟩

end OrdinalRay

#print axioms OrdinalRay.common_neighbors_in_ehm_interaction_clique
