import W19NeighborhoodFusion
import W19UniformRanks

/-! A full countable limit-order copy on which every neighborhood is
individually bounded, but their internal order types are jointly cofinal.
This necessary condition uses the actual graph and both countergraph
hypotheses. It is not an impossibility result for those hypotheses. -/
namespace W19CountergraphNormalForm
open Ordinal Set
universe u
variable {V : Type u} [LinearOrder V] [WellFoundedLT V] [NoMaxOrder V]
  [Countable V] [Nonempty V]

theorem bounded_cofinal_independent_neighborhoods {γ : Ordinal.{u}}
    (hγ : γ ≠ 0) (hV : typeLT V = ω ^ (ω ^ γ)) (g : SimpleGraph V)
    (ht : g.CliqueFree 3)
    (hn : ∀ I : Set V, g.IsIndepSet I → typeLT I ≠ ω ^ (ω ^ γ))
    (S : Set V) (hS : typeLT S = ω ^ (ω ^ γ)) :
    ∃ W ⊆ S, typeLT W = ω ^ (ω ^ γ) ∧
      (∀ v : V, ∃ z ∈ W, ∀ y ∈ W, z < y → ¬ g.Adj v y) ∧
      ∀ θ < typeLT W, ∃ v ∈ W, ∃ z ∈ W, ∃ I : Set V, I ⊆ W ∧
        I ⊆ g.neighborSet v ∧ I ⊆ Set.Iic z ∧ g.IsIndepSet I ∧ θ < typeLT I := by
  classical
  obtain ⟨W,hWS,hW,hcut⟩ :=
    W19NeighborhoodPruning.locally_bounded_full_copy hV g ht hn S hS
  refine ⟨W,hWS,hW,hcut,?_⟩
  intro θ hθ
  letI : Nonempty W := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [hW]; exact opow_ne_zero _ omega0_ne_zero)
  let e : W ↪o V := OrderEmbedding.subtype (· ∈ W)
  let graph := g.comap e
  have noFull (J : Set W) (hi : graph.IsIndepSet J) : typeLT J ≠ typeLT W := by
    obtain ⟨hA,hT⟩ := W19OrdinalCoreNarrow.independent_image_of_comap e g hi
    exact fun eq => hn _ hA ((hT.trans eq).trans hW)
  obtain ⟨v,hv⟩ := W19UniformRanks.cofinal_neighborhoods hγ hW graph noFull θ hθ
  have htri : graph.CliqueFree 3 :=
    ht.comap (SimpleGraph.Embedding.comap e.toEmbedding g).isContained
  obtain ⟨hi,hord⟩ := W19OrdinalCoreNarrow.independent_image_of_comap e g
    (graph.isIndepSet_neighborSet_of_triangleFree htri v)
  obtain ⟨z,hz,hbound⟩ := hcut v.val
  refine ⟨v.val,v.property,z,hz,e '' graph.neighborSet v,?_,?_,?_,hi,hv.trans_eq hord.symm⟩
  · rintro y ⟨w,_,rfl⟩
    exact w.property
  · rintro y ⟨w,hw,rfl⟩
    exact hw
  · rintro y ⟨w,hw,rfl⟩
    exact le_of_not_gt (fun h => hbound w.val w.property h hw)

end W19CountergraphNormalForm
