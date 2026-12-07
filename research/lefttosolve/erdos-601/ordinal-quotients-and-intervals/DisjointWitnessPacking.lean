import Mathlib.Data.Set.Pairwise.Lattice
import Mathlib.Order.Zorn

namespace OrdinalRay

open Set

/-- If every large subset of J contains a nonempty witness, then pairwise
disjoint witnesses cover J except for a remainder which is no longer large. -/
theorem pack_witnesses {V : Type*} (J : Set V) (large witness : Set V → Prop)
    (find : ∀ A ⊆ J, large A → ∃ B ⊆ A, B.Nonempty ∧ witness B) :
    ∃ M : Set (Set V), (∀ B ∈ M, B ⊆ J ∧ witness B) ∧ M.Pairwise Disjoint ∧
      ¬ large (J \ ⋃₀ M) := by
  classical
  let ok (M : Set (Set V)) := (∀ B ∈ M, B ⊆ J ∧ witness B) ∧ M.Pairwise Disjoint
  obtain ⟨M,good,maximal⟩ := zorn_subset {M | ok M} (by
    intro C allowable chain
    refine ⟨⋃₀ C, ⟨?_,(pairwise_sUnion chain.directedOn).mpr (fun D hD => (allowable hD).2)⟩,
      fun D hD => subset_sUnion_of_mem hD⟩
    intro B hB
    obtain ⟨D,hD,hB⟩ := mem_sUnion.mp hB
    exact (allowable hD).1 B hB)
  refine ⟨M,good.1,good.2,?_⟩
  intro remains
  obtain ⟨B,sub,⟨x,hx⟩,w⟩ := find (J \ ⋃₀ M) (fun _ h => h.1) remains
  have disj (D : Set V) (hD : D ∈ M) : Disjoint B D :=
    Set.disjoint_left.mpr (fun _ hy hd => (sub hy).2 (mem_sUnion.mpr ⟨D,hD,hd⟩))
  have bigger : ok (insert B M) := by
    constructor
    · intro D hD
      rcases Set.mem_insert_iff.mp hD with rfl | hD
      · exact ⟨fun _ h => (sub h).1,w⟩
      · exact good.1 D hD
    · exact good.2.insert fun D hD _ => ⟨disj D hD,(disj D hD).symm⟩
  have hB : B ∈ M := maximal bigger (subset_insert B M) (mem_insert B M)
  exact (sub hx).2 (mem_sUnion.mpr ⟨B,hB,hx⟩)

end OrdinalRay

#print axioms OrdinalRay.pack_witnesses
