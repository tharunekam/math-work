import W390PullClean
import W390LocalStructure

namespace W390Clone

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem induced_subset_faces (G : Finset (Finset V))
    (hG : G ⊆ Finset.univ.powersetCard 3) (S : Finset V) :
    G.hypergraphInduce S ⊆ S.powersetCard 3 := by
  intro e he
  obtain ⟨hedge, sub⟩ := Finset.mem_filter.mp he
  exact Finset.mem_powersetCard.mpr ⟨sub, (Finset.mem_powersetCard.mp (hG hedge)).2⟩

theorem cleanOn_univ_iff (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3) :
    CleanOn G Finset.univ ↔ W390Structure.Clean G := by
  constructor
  · intro h
    constructor
    · rintro ⟨S, hs, all⟩
      have eq : G.hypergraphInduce S = S.powersetCard 3 := by
        apply le_antisymm (induced_subset_faces G hG S)
        intro e he
        exact Finset.mem_filter.mpr ⟨all he, (Finset.mem_powersetCard.mp he).1⟩
      apply (h S (Finset.subset_univ _) hs).2
      simpa only [eq, Finset.card_powersetCard, hs] using (show (4 : ℕ).choose 3 = 4 by decide)
    · exact fun S hs => (h S (Finset.subset_univ _) hs).1
  · rintro ⟨noFour, noOne⟩ S _ hs
    refine ⟨noOne S hs, ?_⟩
    intro eq
    have eqset : G.hypergraphInduce S = S.powersetCard 3 := by
      apply Finset.eq_of_subset_of_card_le (induced_subset_faces G hG S)
      simpa only [Finset.card_powersetCard, hs, eq] using (show (4 : ℕ).choose 3 ≤ 4 by decide)
    apply noFour
    refine ⟨S, hs, ?_⟩
    intro e he
    have hi : e ∈ G.hypergraphInduce S := eqset.symm ▸ he
    exact (Finset.mem_filter.mp hi).1

/-- Induced four-sets forbidden by the simultaneous removal problem. -/
def violations (G : Finset (Finset V)) : Finset (Finset V) :=
  (Finset.univ.powersetCard 4).filter (fun S =>
    (G.hypergraphInduce S).card = 1 ∨ (G.hypergraphInduce S).card = 4)

theorem mem_violations (G : Finset (Finset V)) (S : Finset V) :
    S ∈ violations G ↔ S.card = 4 ∧
      ((G.hypergraphInduce S).card = 1 ∨ (G.hypergraphInduce S).card = 4) := by
  simp only [violations, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]

end W390Clone
