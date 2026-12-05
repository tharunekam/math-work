import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1

open SimpleGraph

/-- A square, an octagon, or a cycle of length sixteen gives the required power of two. -/
private theorem powerOfCycle {V : Type} (G : SimpleGraph V)
    (h : SimpleGraph.cycleGraph 4 ⊑ G ∨ SimpleGraph.cycleGraph 8 ⊑ G ∨ SimpleGraph.cycleGraph 16 ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ SimpleGraph.cycleGraph (2^k) ⊑ G := by
  rcases h with four | eight | sixteen
  · exact ⟨2, by decide, four⟩
  · exact ⟨3, by decide, eight⟩
  · exact ⟨4, by decide, sixteen⟩
