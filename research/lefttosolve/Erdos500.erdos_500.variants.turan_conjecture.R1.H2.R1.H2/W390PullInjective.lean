import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib.Tactic

namespace W390Clone

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

/-- A triple is an edge when its image is an edge of the host. -/
def pull (f : V → W) (G : Finset (Finset W)) : Finset (Finset V) :=
  (Finset.univ.powersetCard 3).filter (fun e => e.image f ∈ G)

omit [DecidableEq V] in
theorem mem_pull (f : V → W) (G : Finset (Finset W)) (e : Finset V) :
    e ∈ pull f G ↔ e.card = 3 ∧ e.image f ∈ G := by
  simp only [pull, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]

omit [DecidableEq V] in
theorem pull_uniform (f : V → W) (G : Finset (Finset W)) :
    pull f G ⊆ Finset.univ.powersetCard 3 := by
  intro e he
  exact (Finset.mem_filter.mp he).1

theorem mem_induced_pull (f : V → W) (G : Finset (Finset W)) (S e : Finset V) :
    e ∈ (pull f G).hypergraphInduce S ↔ e.card = 3 ∧ e.image f ∈ G ∧ e ⊆ S := by
  rw [Finset.hypergraphInduce, Finset.mem_filter, mem_pull]
  tauto

omit [Fintype V] [DecidableEq V] in
private theorem subset_of_image_subset {f : V → W} {S e t : Finset V}
    (hf : Set.InjOn f (↑S : Set V)) (he : e ⊆ S) (ht : t ⊆ S)
    (h : e.image f ⊆ t.image f) : e ⊆ t := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem f hx))
  have eq : y = x := hf (ht hy) (he hx) hyx
  exact eq ▸ hy

/-- On a vertex set where the map is injective it preserves the induced count. -/
theorem induced_card_of_injOn [Fintype W] (f : V → W) (G : Finset (Finset W))
    (hG : G ⊆ Finset.univ.powersetCard 3) (S : Finset V)
    (hf : Set.InjOn f (↑S : Set V)) :
    ((pull f G).hypergraphInduce S).card = (G.hypergraphInduce (S.image f)).card := by
  classical
  let E := (pull f G).hypergraphInduce S
  have forward : E.image (Finset.image f) = G.hypergraphInduce (S.image f) := by
    ext t
    constructor
    · intro ht
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨_, edge, sub⟩ := (mem_induced_pull f G S e).mp he
      exact Finset.mem_filter.mpr ⟨edge, Finset.image_subset_image sub⟩
    · intro ht
      obtain ⟨edge, sub⟩ := Finset.mem_filter.mp ht
      let e := S.filter (fun x => f x ∈ t)
      have heS : e ⊆ S := Finset.filter_subset _ _
      have hmap : e.image f = t := by
        ext w
        constructor
        · intro hw
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
          exact (Finset.mem_filter.mp hx).2
        · intro hw
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (sub hw)
          exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hw⟩, rfl⟩
      have hinj : Set.InjOn f (↑e : Set V) := fun _ hx _ hy => hf (heS hx) (heS hy)
      have hcard : e.card = 3 := by
        rw [← Finset.card_image_of_injOn hinj, hmap]
        exact (Finset.mem_powersetCard.mp (hG edge)).2
      exact Finset.mem_image.mpr ⟨e, (mem_induced_pull f G S e).mpr
        ⟨hcard, hmap.symm ▸ edge, heS⟩, hmap⟩
  have hinj : Set.InjOn (Finset.image f) (↑E : Set (Finset V)) := by
    intro e he t ht eq
    have heS := ((mem_induced_pull f G S e).mp he).2.2
    have htS := ((mem_induced_pull f G S t).mp ht).2.2
    exact Finset.Subset.antisymm (subset_of_image_subset hf heS htS eq.subset)
      (subset_of_image_subset hf htS heS eq.symm.subset)
  exact (Finset.card_image_of_injOn hinj).symm.trans (congrArg Finset.card forward)

end W390Clone
