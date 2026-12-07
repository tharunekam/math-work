import FleetHelpers.FullStarStability

namespace FleetHelpers.FullStarDeficit
open Finset FleetHelpers.TwoColourCompletion FleetHelpers.FullStarColourNecessity FleetHelpers.FullStarStability

variable {V : Type*} [Fintype V] [DecidableEq V]

def added (G : Finset (Finset (Enlarged V))) := (unused G).image (one false)

theorem fillContains (G : Finset (Finset (Enlarged V))) (full : ∀ v : V,two v∈G) :
    completion (base G) (red G) ⊆ G∪added G := by
  classical
  intro T ht
  rcases mem_union.mp ht with first|both
  · rcases mem_union.mp first with anc|lnk
    · obtain ⟨S,hS,rfl⟩ := mem_image.mp anc
      exact mem_union_left _ (mem_filter.mp hS).2
    · obtain ⟨P,hP,rfl⟩ := mem_image.mp lnk
      by_cases yes : one true P∈G
      · have painted : red G P=true := decide_eq_true yes
        rw [painted]
        exact mem_union_left _ yes
      · have painted : red G P=false := decide_eq_false yes
        rw [painted]
        by_cases other : one false P∈G
        · exact mem_union_left _ other
        · apply mem_union_right
          apply mem_image.mpr
          refine ⟨P,mem_sdiff.mpr ⟨hP,?_⟩,rfl⟩
          rintro h
          rcases mem_union.mp h with f|t
          · exact other (mem_filter.mp f).2
          · exact yes (mem_filter.mp t).2
  · obtain ⟨v,_,rfl⟩ := mem_image.mp both
    exact mem_union_left _ (full v)

/-- The deficiency of a full star is exactly the number of unused old pairs. -/
theorem exactCount (G : Finset (Finset (Enlarged V))) (u : G.IsUniform 3)
    (safe : ¬G.ContainsCompleteHypergraph 3 4) (full : ∀ v : V,two v∈G) :
    G.card+(unused G).card=(base G).card+(Fintype.card V).choose 2+Fintype.card V := by
  classical
  have below := card_le_card (fillContains G full)
  rw [cardCompletion] at below
  have unionBound := card_union_le G (added G)
  have extra : (added G).card≤(unused G).card := card_image_le
  have usage := usedSlotCount G u
  have sep := fullSeparate G safe full
  have hs : rootLink G false∪rootLink G true⊆pairs := union_subset (filter_subset _ _) (filter_subset _ _)
  have both := card_union_of_disjoint sep
  have total : (pairs (V:=V)).card=(Fintype.card V).choose 2 := by simp [pairs]
  have unusedSize : (unused G).card=(pairs (V:=V)).card-(rootLink G false∪rootLink G true).card :=
    card_sdiff_of_subset hs
  have sizeBound := card_le_card hs
  omega

/-- Completing every unused pair with a false-root edge reconstructs the entire
canonical two-colour expansion. This identity concerns edge sets, regardless
of whether any newly added edge creates a tetrahedron. -/
theorem fillExactly (G : Finset (Finset (Enlarged V))) (u : G.IsUniform 3)
    (safe : ¬G.ContainsCompleteHypergraph 3 4) (full : ∀ v : V,two v∈G) :
    completion (base G) (red G)=G∪added G := by
  apply eq_of_subset_of_card_le (fillContains G full)
  rw [cardCompletion,←exactCount G u safe full]
  exact (card_union_le G (added G)).trans (Nat.add_le_add_left (show (added G).card≤(unused G).card from card_image_le) _)

#print axioms fillContains
#print axioms exactCount
#print axioms fillExactly
end FleetHelpers.FullStarDeficit
