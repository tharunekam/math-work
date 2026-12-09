import DisjointWitnessPacking
import EHMInteractionCliques

/-! # Packing row-interaction cliques at the Erdős–Hajnal–Milner boundary -/

namespace OrdinalRay

open Set Cardinal Ordinal SimpleGraph
open scoped Cardinal

/-- A counterexample at the EHM boundary admits a packing of countably
infinite row-interaction cliques covering all but countably many rows of
any selected family. Each finite prefix has uncountably many common
neighbors in the selected family. -/
theorem pack_ehm_interaction_cliques {I V : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder V] [WellFoundedLT V] (G : SimpleGraph (I ×ₗ V)) (rayless : ¬ HasRay G)
    (largeRows : (ω_ 1) ^ (ω + 1) ≤ typeLT V)
    (noFull : (ω_ 1) ^ (ω + 2 : Ordinal.{0}) ∉ independentSpectrum G) (J : Set I) :
    ∃ M : Set (Set I), (∀ B ∈ M, B ⊆ J ∧ ∃ f : ℕ → I, B = range f ∧
      Function.Injective f ∧ (∀ i j, i < j → (rowInteraction G).Adj (f i) (f j)) ∧
      ∀ n, ℵ₁ ≤ #({y ∈ J | ∀ i, i < n → (rowInteraction G).Adj (f i) y} : Set I)) ∧
      M.Pairwise Disjoint ∧ #(J \ ⋃₀ M : Set I) < ℵ₁ := by
  let witness (B : Set I) := ∃ f : ℕ → I, B = range f ∧ Function.Injective f ∧
    (∀ i j, i < j → (rowInteraction G).Adj (f i) (f j)) ∧
    ∀ n, ℵ₁ ≤ #({y ∈ J | ∀ i, i < n → (rowInteraction G).Adj (f i) y} : Set I)
  have find (A : Set I) (sub : A ⊆ J) (many : ℵ₁ ≤ #A) :
      ∃ B ⊆ A, B.Nonempty ∧ witness B := by
    obtain ⟨f,inj,inside,clique,ext⟩ :=
      common_neighbors_in_ehm_interaction_clique G rayless largeRows noFull A many
    refine ⟨range f,Set.range_subset_iff.mpr inside,⟨f 0,⟨0,rfl⟩⟩,f,rfl,inj,clique,?_⟩
    intro n
    exact (ext n).trans (Cardinal.mk_le_mk_of_subset (fun _ h => ⟨sub h.1,h.2⟩))
  obtain ⟨M,good,disj,small⟩ := pack_witnesses J (fun A => ℵ₁ ≤ #A) witness find
  exact ⟨M,good,disj,lt_of_not_ge small⟩

end OrdinalRay

#print axioms OrdinalRay.pack_ehm_interaction_cliques
