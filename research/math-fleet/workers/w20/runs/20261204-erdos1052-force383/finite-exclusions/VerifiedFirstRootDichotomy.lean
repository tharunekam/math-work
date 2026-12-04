import Mathlib

open scoped BigOperators

namespace FleetInitialSupport

/-- The fully checked first root leaves exactly two possibilities for the
second-smallest prime, with an explicit gap above it in each case. -/
theorem residual_prime_dichotomy (p : ℕ) (pp : p.Prime) (big : 2 ^ 200 ≤ p)
    (pm : p % 3 = 2) (R : Finset ℕ) (primes : ∀ r ∈ R, r.Prime ∧ 107 ≤ r)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    (member127 : 127 ∈ R) (first_gap : ∀ r ∈ R, r ≠ 127 → 199 ≤ r) :
    (281 ∈ R ∧ 383 ∉ R ∧ ∀ r ∈ R, r ≠ 127 → r ≠ 281 → 681 ≤ r) ∨
      (383 ∈ R ∧ 281 ∉ R ∧ ∀ r ∈ R, r ≠ 127 → r ≠ 383 → 414 ≤ r) := by
  have positive : ∀ r ∈ R, 0 < r := fun r hr => (primes r hr).1.pos
  by_cases h : 383 ∈ R
  · have gap := FleetGapAfter383.gap_after_383 p R
      ((show 20 ≤ 2 ^ 200 by norm_num).trans big) positive member127 h balance
    have absent : 281 ∉ R := by
      intro mem
      have impossible := gap 281 mem (by decide) (by decide)
      omega
    exact Or.inr ⟨h, absent, gap⟩
  · have has281 : 281 ∈ R := by
      rcases no383_root_split p pp big pm R primes balance member127 first_gap h with
        ⟨_, witness⟩ | ⟨member, _⟩
      · exact (FleetCertificate.ForestChunks.no383_initial_absent witness).elim
      · exact member
    refine Or.inl ⟨has281, h, ?_⟩
    intro r hr n127 n281
    exact gap_after127_281 p R ((show 28 ≤ 2^200 by norm_num).trans big)
      positive member127 has281 balance r (Finset.mem_erase.mpr ⟨n281, Finset.mem_erase.mpr ⟨n127,hr⟩⟩)

end FleetInitialSupport
