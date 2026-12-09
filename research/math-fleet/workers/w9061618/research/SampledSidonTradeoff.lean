import SampledSidonTradeoffFamily

/-! The two-sevenths and three-sevenths instance of the sampled Sidon family. -/

namespace DenseSidon.SampledTradeoff

open DenseSidon.Greedy DenseSidon.SampledFamily

private def parameters : Exponents := ⟨4, 3, by decide, by decide, by decide⟩

/-- Preserve every initial membership decision while obtaining a two-sevenths
count eventually and a three-sevenths count on arbitrarily large cutoffs. -/
theorem seeded_two_sevenths_and_three_sevenths (P : Finset ℕ) (B : ℕ)
    (bounded : ∀ x ∈ P, 0<x ∧ x≤B) (ps : Sidon (fun x => x ∈ P)) :
    ∃ S : Set ℕ, (∀ x, x ≤ B → (x ∈ S ↔ x ∈ P)) ∧ IsSidon S ∧ S.Infinite ∧
      (∀ x ∈ S, 0 < x) ∧
      (∃ T, ∀ N, T ≤ N → N^2 ≤ (1024^2*16^7)*(Set.Icc 1 N ∩ S).ncard^7) ∧
      ∀ M, ∃ N, M < N ∧ N^3 ≤ 1024^3*(Set.Icc 1 N ∩ S).ncard^7 := by
  obtain ⟨S, prefix, sidon, infinite, positive, regular, cofinal⟩ :=
    Construction.seeded_sidon_exponent_tradeoff parameters P B bounded ps
  obtain ⟨T, hT⟩ := regular
  refine ⟨S, prefix, sidon, infinite, positive, ⟨T, ?_⟩, cofinal⟩
  intro N hN
  let A := (Set.Icc 1 N ∩ S).ncard
  have raw := hT N hN
  change N^4 ≤ (1024^4*16^14)*A^14 at raw
  have sq : (N^2)^2 ≤ ((1024^2*16^7)*A^7)^2 := calc
    _ = N^4 := by ring
    _ ≤ _ := raw
    _ = _ := by ring
  exact le_of_not_gt fun h => (not_lt_of_ge sq) (Nat.pow_lt_pow_left h (by decide))

theorem exists_two_sevenths_and_three_sevenths :
    ∃ S : Set ℕ, IsSidon S ∧ S.Infinite ∧ (∀ x ∈ S, 0 < x) ∧
      (∃ T, ∀ N, T ≤ N → N^2 ≤ (1024^2*16^7)*(Set.Icc 1 N ∩ S).ncard^7) ∧
      ∀ M, ∃ N, M < N ∧ N^3 ≤ 1024^3*(Set.Icc 1 N ∩ S).ncard^7 := by
  have emptySidon : Sidon (fun x : ℕ => x ∈ (∅ : Finset ℕ)) := by
    intro a b c d h
    simp at h
  obtain ⟨S, _, h⟩ := seeded_two_sevenths_and_three_sevenths ∅ 0
    (by intro x h; simp at h) emptySidon
  exact ⟨S, h⟩

end DenseSidon.SampledTradeoff

#print axioms DenseSidon.SampledTradeoff.exists_two_sevenths_and_three_sevenths
#print axioms DenseSidon.SampledTradeoff.seeded_two_sevenths_and_three_sevenths
