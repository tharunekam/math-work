import Wilson25Complete
import Level25Canonical

theorem Wilson25Core.wilson_at_twenty_four :
    OMA.S_oeis_a059958.a 24 = OMA.S_oeis_a059958.base 24 - 1 :=
  Wilson25Core.wilson_at_24_of_search Wilson25Proofs.complete

theorem Wilson25Core.maximum_through_level_24_witness :
    (∀ m : ℕ, 1 ≤ m → m ≤ WilsonUpper.m24 → (m * (m + 1)).primeFactors.card ≤ 24) ∧
      (WilsonUpper.m24 * (WilsonUpper.m24 + 1)).primeFactors.card = 24 := by
  refine ⟨?_, WilsonUpper.counts_24.1⟩
  intro m hm hu
  exact Nat.le_of_lt_succ (Wilson25Core.no_level25_of_reject Wilson25Proofs.complete m hm hu)

#print axioms Wilson25Core.wilson_at_twenty_four
#print axioms Wilson25Core.maximum_through_level_24_witness
