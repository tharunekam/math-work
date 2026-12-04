-- Append after all checked components and ProfileWordContradiction.
-- The binder list and conclusion below reproduce the registered proposition.
namespace OMA

open OMA.S_mo_489584 OMA.CoinProfileFromPayments489584
open OMA.CoinNormalCount489584 OMA.CoinResolution489584

theorem proof :
    ∀ S : Set ℕ, (∀ a ∈ S, 0 < a) →
      (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2 * a) →
      (∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a + D < c) →
      UniqueSSR S →
      S = Set.range (fun k : ℕ => 2 ^ k) := by
  intro S hpos hg hgap hu
  rcases binary_or_profile hpos hg hgap hu with heq | ⟨R, _, p, H, hR, _, hp, hH,
    ⟨A, hdiv⟩, ⟨N, htail⟩, hprof⟩
  · exact heq
  · cases H with
    | zero => omega
    | succ q =>
      have hq : 0 < q := by omega
      have hs := factorial_word_asymptotic hu hpos R hR p q A N hp hq hdiv htail hprof
      exact (false_of_profile_factorial_words hu hpos R hR p q A hp hq hdiv hprof hs).elim

end OMA

#print axioms OMA.proof
