import Wilson25Complete
import Level25Canonical

namespace Wilson25Core
open OMA.S_oeis_a059958

theorem wilson_at_twenty_four : a 24 = base 24 - 1 :=
  wilson_at_24_of_search Wilson25Proofs.complete

theorem maximum_through_level_24_witness :
    (∀ m : ℕ, 1 ≤ m → m ≤ WilsonUpper.m24 → (m * (m + 1)).primeFactors.card ≤ 24) ∧
      (WilsonUpper.m24 * (WilsonUpper.m24 + 1)).primeFactors.card = 24 := by
  refine ⟨?_, WilsonUpper.counts_24.1⟩
  intro m hm hu
  exact Nat.le_of_lt_succ (no_level25_of_reject Wilson25Proofs.complete m hm hu)

theorem all_higher_thresholds_after_24 (n : ℕ) (hn : 25 ≤ n) : WilsonUpper.m24 < a n := by
  obtain ⟨hpos, hge⟩ := Record23.least_spec n
  by_contra! bound
  have hlt := no_level25_of_reject Wilson25Proofs.complete (a n) hpos bound
  change ((a n) * (a n + 1)).primeFactors.card < 25 at hlt
  change n ≤ ((a n) * (a n + 1)).primeFactors.card at hge
  omega

theorem narrowed_25_interval :
    11633946302454493380 < a 25 ∧ a 25 ≤ 63802619805897502530 :=
  ⟨all_higher_thresholds_after_24 25 (by decide), WilsonUpper.upper_25.1⟩

theorem threshold_24_strictly_before_25 : a 24 < a 25 :=
  WilsonUpper.upper_24.1.trans_lt (all_higher_thresholds_after_24 25 (by decide))

#print axioms wilson_at_twenty_four
#print axioms maximum_through_level_24_witness
#print axioms all_higher_thresholds_after_24
#print axioms narrowed_25_interval
#print axioms threshold_24_strictly_before_25
end Wilson25Core
