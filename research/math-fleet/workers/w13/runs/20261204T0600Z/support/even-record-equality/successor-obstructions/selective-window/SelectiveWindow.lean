module
public import Mathlib.Tactic
@[expose] public section
namespace W13SelectiveWindow

/-- Summing a per-residue-class progression count. Each class can lose at
most one hit relative to length/p. The inputs describe actual finite counts. -/
theorem selected_progressions_count (S : Finset ℕ) (len hits : ℕ → ℕ) (p : ℕ)
    (h : ∀ a ∈ S, len a ≤ p * (hits a + 1)) :
    (∑ a ∈ S, len a) ≤ p * ((∑ a ∈ S, hits a) + S.card) := by
  calc
    (∑ a ∈ S, len a) ≤ ∑ a ∈ S, p * (hits a + 1) :=
      Finset.sum_le_sum h
    _ = p * ((∑ a ∈ S, hits a) + S.card) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp

/-- Quotient form of the same finite loss bound. -/
theorem selected_progressions_quotient (S : Finset ℕ) (len hits : ℕ → ℕ)
    {p : ℕ} (hp : 0 < p)
    (h : ∀ a ∈ S, len a ≤ p * (hits a + 1)) :
    (∑ a ∈ S, len a) / p ≤ (∑ a ∈ S, hits a) + S.card := by
  have h₁ := selected_progressions_count S len hits p h
  have h₂ := Nat.div_mul_le_self (∑ a ∈ S, len a) p
  apply Nat.le_of_mul_le_mul_right (k := p) _ hp
  simpa [Nat.mul_comm p] using le_trans h₂ h₁

/-- Disjoint deterministic counts are charged before the marked primes. -/
theorem selective_budget {R small mid H lowerSmall lowerMid : ℕ}
    (h : R + small + mid ≤ H) (hs : lowerSmall ≤ small)
    (hm : lowerMid ≤ mid) : R + lowerSmall + lowerMid ≤ H := by
  omega

#print axioms selected_progressions_count
#print axioms selected_progressions_quotient
#print axioms selective_budget
end W13SelectiveWindow
