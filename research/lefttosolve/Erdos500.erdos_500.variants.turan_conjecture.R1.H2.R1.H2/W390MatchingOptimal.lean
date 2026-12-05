import W390Matching

namespace W390Matching

/-- Each of the disjoint blocks requires a separate triple edit in any repair.
The empty repair attains this lower bound. -/
theorem edits_lower {k : ℕ} (G : Finset (Finset (Vertex k)))
    (hG : G ⊆ Finset.univ.powersetCard 3)
    (good : ∀ S : Finset (Vertex k), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) :
    k ≤ (matching k \ G).card + (G \ matching k).card := by
  classical
  let D := (matching k \ G) ∪ (G \ matching k)
  have changed : ∀ i : Fin k, ∃ e ∈ D, e ⊆ block i := by
    intro i
    by_contra h
    have same : G.hypergraphInduce (block i) = (matching k).hypergraphInduce (block i) := by
      ext e
      simp only [Finset.hypergraphInduce, Finset.mem_filter]
      constructor
      · rintro ⟨eg, es⟩
        refine ⟨?_, es⟩
        by_contra em
        exact h ⟨e, Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨eg, em⟩)), es⟩
      · rintro ⟨em, es⟩
        refine ⟨?_, es⟩
        by_contra eg
        exact h ⟨e, Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨em, eg⟩)), es⟩
    apply good (block i) (block_card i)
    rw [same, block_induces_edge, Finset.card_singleton]
  choose f hf hblock using changed
  have hinj : Function.Injective f := by
    intro i j eq
    have card : (f i).card = 3 := by
      rcases Finset.mem_union.mp (hf i) with hm | hg
      · exact (Finset.mem_powersetCard.mp (matching_uniform k (Finset.mem_sdiff.mp hm).1)).2
      · exact (Finset.mem_powersetCard.mp (hG (Finset.mem_sdiff.mp hg).1)).2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (f i).card by omega)
    have hi := (mem_block i x).mp (hblock i hx)
    have hj := (mem_block j x).mp (hblock j (eq ▸ hx))
    exact hi.symm.trans hj
  have sub : Finset.univ.image f ⊆ D := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact hf i
  have hd : Disjoint (matching k \ G) (G \ matching k) := by
    apply Finset.disjoint_left.mpr
    intro e hm hg
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_sdiff.mp hg).1
  calc
    k = (Finset.univ.image f).card := by simp [Finset.card_image_of_injective _ hinj]
    _ ≤ D.card := Finset.card_le_card sub
    _ = _ := Finset.card_union_of_disjoint hd

/-- Exact normalized witness density, in a form valid even with no vertices. -/
theorem witness_density_identity (k : ℕ) :
    (oneEdgeSets k).card * ((k * 4 - 1) * (k * 4 - 2)) = 6 * (k * 4).choose 4 := by
  have h : (k * 4 - 3) * ((k * 4 - 2) * ((k * 4 - 1) * (k * 4 * 1))) =
      24 * (k * 4).choose 4 :=
    Nat.descFactorial_eq_factorial_mul_choose (k * 4) 4
  rw [oneEdgeSets_card]
  nlinarith only [h]

/-- The fraction of bad four-sets is at most the reciprocal of the square of
the number of blocks, though every transversal meets at least one vertex per block. -/
theorem witness_fraction_bound (k : ℕ) :
    (oneEdgeSets k).card * k ^ 2 ≤ (k * 4).choose 4 := by
  by_cases hk : k = 0
  · subst k
    simp
  have h₁ : 3 * k ≤ k * 4 - 1 := by omega
  have h₂ : 2 * k ≤ k * 4 - 2 := by omega
  have h : 6 * ((oneEdgeSets k).card * k ^ 2) ≤ 6 * (k * 4).choose 4 := calc
    6 * ((oneEdgeSets k).card * k ^ 2) =
        (oneEdgeSets k).card * ((3 * k) * (2 * k)) := by ring
    _ ≤ (oneEdgeSets k).card * ((k * 4 - 1) * (k * 4 - 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)
    _ = 6 * (k * 4).choose 4 := witness_density_identity k
  omega

end W390Matching
