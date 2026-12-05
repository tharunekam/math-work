import WeightedClasses

open Finset

namespace Erdos19Packing

/-- If each color class meets each of three witness predicates, its population
plus its total double-neighborhood budget covers three places per color. -/
theorem three_color_witness_budget {α : Type*} [DecidableEq α] {n : ℕ}
    (S : Finset α) (c : α → Fin n) (P Q R : α → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (pHits : ∀ i, ∃ a ∈ S, c a = i ∧ P a)
    (qHits : ∀ i, ∃ a ∈ S, c a = i ∧ Q a)
    (rHits : ∀ i, ∃ a ∈ S, c a = i ∧ R a) :
    3 * n ≤ S.card + (S.filter (fun a => P a ∧ Q a)).card +
      (S.filter (fun a => P a ∧ R a)).card + (S.filter (fun a => Q a ∧ R a)).card := by
  classical
  let F (i : Fin n) := S.filter fun a => c a = i
  let G := (univ : Finset (Fin n)).image F
  have inj : Function.Injective F := by
    intro i j eqn
    obtain ⟨a, ha, ai, _⟩ := pHits i
    have af : a ∈ F i := mem_filter.mpr ⟨ha, ai⟩
    have ag : a ∈ F j := eqn ▸ af
    exact ai.symm.trans (mem_filter.mp ag).2
  have cardG : G.card = n := by
    change ((univ : Finset (Fin n)).image F).card = n
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  have covered (g) (hg : g ∈ G) : g ⊆ S := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hg
    exact filter_subset _ _
  have apart (g) (hg : g ∈ G) (h) (hh : h ∈ G) (ne : g ≠ h) : Disjoint g h := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hg
    obtain ⟨j, _, rfl⟩ := mem_image.mp hh
    exact disjoint_left.mpr (fun a hai haj =>
      ne (congrArg F ((mem_filter.mp hai).2.symm.trans (mem_filter.mp haj).2)))
  have union : G.biUnion id = S := by
    apply Finset.Subset.antisymm
    · intro a ha
      obtain ⟨g, hg, hag⟩ := mem_biUnion.mp ha
      exact covered g hg hag
    · intro a ha
      exact mem_biUnion.mpr ⟨F (c a), mem_image_of_mem F (mem_univ _), mem_filter.mpr ⟨ha, rfl⟩⟩
  have liftHits (test : α → Prop) (hit : ∀ i, ∃ a ∈ S, c a = i ∧ test a) :
      ∀ g ∈ G, ∃ a ∈ g, test a := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := mem_image.mp hg
    obtain ⟨a, ha, ai, pa⟩ := hit i
    exact ⟨a, mem_filter.mpr ⟨ha, ai⟩, pa⟩
  have allP := liftHits P pHits
  have occupied (g) (hg : g ∈ G) : g.Nonempty := by
    obtain ⟨a, ha, _⟩ := allP g hg
    exact ⟨a, ha⟩
  have weight := weighted_three_hole_classes G S P Q R covered apart allP
    (liftHits Q qHits) (liftHits R rHits)
  have places := nonempty_class_count G occupied apart
  rw [cardG, union] at places
  omega

end Erdos19Packing
