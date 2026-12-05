import Mathlib

open scoped BigOperators

namespace MathFleet.W28

private theorem single_factor_likelihood (p : ℕ) (s : ℝ) (marked : Prop)
    [Decidable marked] (hp : 2 ≤ p) (hs : 0 < s) :
    (if marked then s / ((p : ℝ) - 1 + s) else 1 - s / ((p : ℝ) - 1 + s)) *
      (1 + (s - 1) / (p : ℝ)) =
    (if marked then s else 1) *
      (if marked then 1 / (p : ℝ) else 1 - 1 / (p : ℝ)) := by
  have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hden : (p : ℝ) - 1 + s ≠ 0 := by linarith
  by_cases h : marked
  · simp only [if_pos h]
    field_simp [hp0, hden] <;> ring
  · simp only [if_neg h]
    field_simp [hp0, hden] <;> ring

private theorem selected_factor_count (P D : Finset ℕ) (hD : D ⊆ P) (s : ℝ) :
    (∏ p ∈ P, if p ∈ D then s else 1) = s ^ D.card := by
  calc
    (∏ p ∈ P, if p ∈ D then s else 1) =
        ∏ p ∈ D, if p ∈ D then s else 1 := by
      symm
      apply Finset.prod_subset hD
      intro p _ h
      simp [h]
    _ = ∏ _p ∈ D, s := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [hp]
    _ = s ^ D.card := by simp

/-- The finite pattern selecting exactly D when coordinate p has odds s/(p-1).
The algebra applies to every set of indices at least two, including sets of primes. -/
theorem prime_odds_tilt :
    ∀ (P D : Finset ℕ), D ⊆ P → (∀ p ∈ P, 2 ≤ p) → ∀ s : ℝ, 0 < s →
      (∏ p ∈ P, if p ∈ D then s / ((p : ℝ) - 1 + s)
        else 1 - s / ((p : ℝ) - 1 + s)) *
        (∏ p ∈ P, (1 + (s - 1) / (p : ℝ))) =
      s ^ D.card * (∏ p ∈ P, if p ∈ D then 1 / (p : ℝ) else 1 - 1 / (p : ℝ)) := by
  intro P D hD hP s hs
  let tilted (p : ℕ) : ℝ :=
    if p ∈ D then s / ((p : ℝ) - 1 + s) else 1 - s / ((p : ℝ) - 1 + s)
  let normalizer (p : ℕ) : ℝ := 1 + (s - 1) / (p : ℝ)
  let original (p : ℕ) : ℝ := if p ∈ D then 1 / (p : ℝ) else 1 - 1 / (p : ℝ)
  change (∏ p ∈ P, tilted p) * (∏ p ∈ P, normalizer p) =
    s ^ D.card * (∏ p ∈ P, original p)
  calc
    _ = ∏ p ∈ P, tilted p * normalizer p := by rw [Finset.prod_mul_distrib]
    _ = ∏ p ∈ P, (if p ∈ D then s else 1) * original p := by
      apply Finset.prod_congr rfl
      intro p hp
      exact single_factor_likelihood p s (p ∈ D) (hP p hp) hs
    _ = (∏ p ∈ P, if p ∈ D then s else 1) * (∏ p ∈ P, original p) :=
      Finset.prod_mul_distrib
    _ = _ := by rw [selected_factor_count P D hD s]

/-- Summing a pointwise likelihood lower bound over any finite event. -/
theorem sum_event_likelihood_lower {ι : Type*} (event : Finset ι)
    (original tilted : ι → ℝ) (c z : ℝ)
    (h : ∀ i ∈ event, c * original i ≤ tilted i * z) :
    c * (∑ i ∈ event, original i) ≤ (∑ i ∈ event, tilted i) * z := by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum h

end MathFleet.W28
