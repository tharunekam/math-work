import ResidualEulerFiniteness
import ResidualBalance

namespace ResidualCardinality

/-- This is the exact natural-number equation in both stripped R4 branches.
The finiteness holds for arbitrary positive residual integers. -/
theorem finite_of_card_bound (q j k₀ M : ℕ) (hq : 0 < q) (hk : 1 ≤ k₀) :
    {a : ℕ | k₀ ≤ a + 1 ∧ ∃ S : Finset ℕ, S.card ≤ M ∧ (∀ p ∈ S, 0 < p) ∧
      (2^a + 1) * (∏ p ∈ S, (1 + p)) =
        2^(a+1-k₀) * q^j * ∏ p ∈ S, p}.Finite := by
  let c : ℚ := (q : ℚ)^j / (2 : ℚ)^(k₀ - 1)
  have hc : 0 < c := by dsimp [c]; positivity
  apply (ResidualEulerFiniteness.finite_bounded_products M _ (binaryWeight_strictMono c hc)).subset
  rintro a ⟨ha, S, hcard, hpos, heq⟩
  refine ⟨S, hcard, hpos, ?_⟩
  simpa only [c, add_comm (1 : ℚ)] using
    (weight_of_residual_balance a k₀ q j S hk ha hpos heq).symm

/-- In an infinite family, arbitrarily large exponents force every valid witness
at that exponent to contain more than any prescribed number of residual factors. -/
theorem infinite_forces_large_witnesses (A : Set ℕ) (R : ℕ → Finset ℕ → Prop)
    (hA : A.Infinite) (hfin : ∀ M : ℕ, {a : ℕ | ∃ S, R a S ∧ S.card ≤ M}.Finite)
    (M B : ℕ) : ∃ a ∈ A, B < a ∧ ∀ S, R a S → M < S.card := by
  have hs : ∃ a ∈ A, a ∉ ({a : ℕ | ∃ S, R a S ∧ S.card ≤ M} ∪ Set.Iic B) := by
    by_contra! hin
    exact hA (((hfin M).union (Set.finite_Iic B)).subset hin)
  obtain ⟨a, ha, hout⟩ := hs
  refine ⟨a, ha, ?_, ?_⟩
  · exact lt_of_not_ge (fun h => hout (Or.inr h))
  · intro S hS
    exact lt_of_not_ge (fun h => hout (Or.inl ⟨S, hS, h⟩))

end ResidualCardinality
