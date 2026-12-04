-- Append after OriginalWordGrowthSuffix, GridDisplaysSuffix, and the
-- original-unit false_of_profile_grid theorem.
open Filter
open scoped Topology

namespace OMA.CoinResolution489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinWordCount489584
open OMA.CoinAnalytic489584 OMA.CoinSignedRows489584

/-- In a genuine period with height q+1≥2, the factorial asymptotic for the
actual ordered words exhausts the hypotheses of the signed contradiction. -/
theorem false_of_profile_factorial_words {S : Set ℕ} (hu : UniqueSSR S)
    (hpos : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p q A : ℕ) (hp : 0 < p) (hq : 0 < q) (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < q+1)
    (hB : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix {s | p*s ∈ S} (q+1) n).card : ℝ) -
        ((q+1).factorial : ℝ) * (n : ℝ)| ≤ C + ε * (n : ℝ)) : False := by
  obtain ⟨_,CM,_,hcrit,_,_⟩ := original_word_growth hu hpos R hR p q (q+2) hp le_rfl hprof
  have hs : 0 < ((q+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (q+1)
  exact false_of_profile_grid hu hpos R hR p q A CM hp hq hdiv hprof hcrit
    (eventual_signedDisplays_lower {s | p*s ∈ S} hq hs hB)

end OMA.CoinResolution489584

#print axioms OMA.CoinResolution489584.false_of_profile_factorial_words
