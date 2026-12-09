import Wilson26Complete
import Level26Canonical

namespace Wilson26Core
open OMA.S_oeis_a059958

theorem wilson_at_twenty_five : a 25 = base 25 - 1 :=
  wilson_at_25_of_search Wilson26Proofs.complete

theorem maximum_through_level_25_witness :
    (∀ m : ℕ, 1 ≤ m → m ≤ WilsonUpper.m25 → (m * (m + 1)).primeFactors.card ≤ 25) ∧
      (WilsonUpper.m25 * (WilsonUpper.m25 + 1)).primeFactors.card = 25 := by
  refine ⟨?_, WilsonUpper.counts_25.1⟩
  intro m hm hu
  exact Nat.le_of_lt_succ (no_level26_of_reject Wilson26Proofs.complete m hm hu)

theorem all_higher_thresholds_after_25 (n : ℕ) (hn : 26 ≤ n) : WilsonUpper.m25 < a n := by
  obtain ⟨hpos, hge⟩ := Record23.least_spec n
  by_contra! bound
  have hlt := no_level26_of_reject Wilson26Proofs.complete (a n) hpos bound
  change ((a n) * (a n + 1)).primeFactors.card < 26 at hlt
  change n ≤ ((a n) * (a n + 1)).primeFactors.card at hge
  omega

#print axioms wilson_at_twenty_five
#print axioms maximum_through_level_25_witness
#print axioms all_higher_thresholds_after_25
end Wilson26Core
