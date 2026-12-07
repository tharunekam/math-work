import FleetHelpers.FullStarColourNecessity

namespace FleetHelpers.FullStarRecovery
open Finset FleetHelpers.TwoColourCompletion FleetHelpers.FullStarColourNecessity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Recover every edge of a capacity-attaining full-star extension, on its
given labelled ground set, from its old core and its true-root link. -/
theorem reconstruct (G : Finset (Finset (Enlarged V))) (u : G.IsUniform 3)
    (safe : ¬G.ContainsCompleteHypergraph 3 4) (full : ∀ v : V,two v∈G)
    (tight : (base G).card+(Fintype.card V).choose 2+Fintype.card V≤G.card) :
    completion (base G) (red G)=G := by
  classical
  have usage := usedSlotCount G u
  have sep := fullSeparate G safe full
  have subset : rootLink G false∪rootLink G true⊆pairs :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have both := card_union_of_disjoint sep
  have total : (pairs (V:=V)).card=(Fintype.card V).choose 2 := by simp [pairs]
  have each := eq_of_subset_of_card_le subset (by omega)
  have coversPair (P : Finset V) (hp : P∈pairs) : one (red G P) P∈G := by
    by_cases hit : one true P∈G
    · have painted : red G P=true := decide_eq_true hit
      simpa only [painted] using hit
    · have painted : red G P=false := decide_eq_false hit
      rw [painted]
      have used : P∈rootLink G false∪rootLink G true := each.symm ▸ hp
      rcases mem_union.mp used with f|t
      · exact (mem_filter.mp f).2
      · exact False.elim (hit (mem_filter.mp t).2)
  apply eq_of_subset_of_card_le
  · apply union_subset
    · apply union_subset
      · rintro T hT
        obtain ⟨P,hP,rfl⟩ := mem_image.mp hT
        exact (mem_filter.mp hP).2
      · rintro T hT
        obtain ⟨P,hP,rfl⟩ := mem_image.mp hT
        exact coversPair P hP
    · rintro T hT
      obtain ⟨v,_,rfl⟩ := mem_image.mp hT
      exact full v
  · rw [cardCompletion]
    have bound := card_le_card subset
    omega

#print axioms reconstruct
end FleetHelpers.FullStarRecovery
