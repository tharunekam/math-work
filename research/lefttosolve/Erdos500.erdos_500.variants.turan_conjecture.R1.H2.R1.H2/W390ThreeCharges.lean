import W390HeavyTransfer

/-! Add independent edit charges from three different heavy-label counts. -/

namespace W390ThreeCharges

open W390Representatives W390WeightedTransversals W390WeightedBlowup W390HeavyTransfer W390Clone

section Weights

variable {V I : Type*} [Fintype V] [DecidableEq I]

theorem triple_weight_by_count (c : V → I) (heavy e : Finset I) (q M : ℕ)
    (sizes : ∀ i, Fintype.card (Fiber c i) = if i ∈ heavy then M else q) (h₃ : e.card = 3) :
    weight c e = M^(e ∩ heavy).card * q^(3 - (e ∩ heavy).card) := by
  have total := Finset.card_inter_add_card_sdiff e heavy
  have others : (e \ heavy).card = 3 - (e ∩ heavy).card := by omega
  rw [weight_by_class c heavy e q M sizes, others]

end Weights

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

private theorem size_of_edit (A B : Finset (Finset I)) (hA : A ⊆ Finset.univ.powersetCard 3)
    (hB : B ⊆ Finset.univ.powersetCard 3) {e : Finset I} (he : e ∈ edits A B) : e.card = 3 := by
  rcases Finset.mem_union.mp he with h | h
  · exact (Finset.mem_powersetCard.mp (hA (Finset.mem_sdiff.mp h).1)).2
  · exact (Finset.mem_powersetCard.mp (hB (Finset.mem_sdiff.mp h).1)).2

/-- Three forced disagreements with respectively zero, one and at least two
heavy labels force three distinct edges, so their weights add. -/
theorem lower (c : V → I) (heavy : Finset I) (q M : ℕ) (hq : 0 < q) (hqM : q ≤ M)
    (sizes : ∀ i, Fintype.card (Fiber c i) = if i ∈ heavy then M else q)
    (A : Finset (Finset I)) (hA : A ⊆ Finset.univ.powersetCard 3)
    (forces : ∀ B : Finset (Finset I), B ⊆ Finset.univ.powersetCard 3 → CleanOn B Finset.univ →
      (∃ e ∈ edits A B, (e ∩ heavy).card = 0) ∧
      (∃ e ∈ edits A B, (e ∩ heavy).card = 1) ∧
      (∃ e ∈ edits A B, 2 ≤ (e ∩ heavy).card))
    (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3) (hc : CleanOn G Finset.univ) :
    q^3 + q^2*M + q*M^2 ≤ (edits (pull c A) G).card := by
  have pos (i) : 0 < Fintype.card (Fiber c i) := by rw [sizes]; split <;> omega
  apply clean_repair_lower c pos A G hA hG hc
  intro B hB hclean
  obtain ⟨⟨e, he, h₀⟩, ⟨f, hf, h₁⟩, ⟨g, hg, h₂⟩⟩ := forces B hB hclean
  have wt₀ : weight c e = q^3 := by
    rw [triple_weight_by_count c heavy e q M sizes (size_of_edit A B hA hB he), h₀]
    simp
  have wt₁ : weight c f = q^2*M := by
    rw [triple_weight_by_count c heavy f q M sizes (size_of_edit A B hA hB hf), h₁]
    simp [mul_comm]
  have wt₂ : q*M^2 ≤ weight c g := by
    have card := size_of_edit A B hA hB hg
    have total := Finset.card_inter_add_card_sdiff g heavy
    rcases (show (g ∩ heavy).card = 2 ∨ (g ∩ heavy).card = 3 by omega) with two | three
    · exact (one_light_two_heavy c heavy g q M sizes card two).ge
    · rw [three_heavy c heavy g q M sizes card three]
      calc
        q*M^2 ≤ M*M^2 := Nat.mul_le_mul_right _ hqM
        _ = M^3 := by ring
  have ef : e ≠ f := by rintro rfl; omega
  have eg : e ≠ g := by rintro rfl; omega
  have fg : f ≠ g := by rintro rfl; omega
  have included : ({e, f, g} : Finset (Finset I)) ⊆ edits A B := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  calc
    _ ≤ weight c e + weight c f + weight c g := by
      rw [wt₀, wt₁]
      exact Nat.add_le_add_left wt₂ _
    _ = ∑ t ∈ ({e, f, g} : Finset (Finset I)), weight c t := by simp [ef, eg, fg, add_assoc]
    _ ≤ weightedCost c A B := Finset.sum_le_sum_of_subset included

end W390ThreeCharges
