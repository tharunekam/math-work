import ResidualOddGap6070
import ResidualPrimeFrontier523

/-! For the registered stripped equation with its outer identity, the
necessary prime factor is at least 523 and lies in the class 1 modulo 6. -/

namespace ResidualOddGap6070

theorem registered_odd_has_prime_ge_523 {a q k k₀ j : ℕ} (T S : Finset ℕ)
    (hq : q.Prime) (q2 : q ≠ 2) (hk : 2 ≤ k) (ha : Odd a)
    (tp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (outer : q^j*((1+q^k)*∏ p ∈ T, (1+p)) = 2^k₀*q^k*∏ p ∈ T,p)
    (eligible : 5 ≤ a ∧ k₀ ≤ a ∧ ¬q ∣ 2^a+1 ∧ Squarefree (2^a+1) ∧
      ∀ r ∈ T, ¬r ∣ 2^a+1)
    (admissible : 1 ≤ S.card ∧ S.card ≤ a+1-k₀ ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
      (2^a+1 ∣ ∏ p ∈ S,p) ∧ (q^j ∣ ∏ p ∈ S,(1+p)) ∧
      (2^a+1)*(∏ p ∈ S,(1+p)) = 2^(a+1-k₀)*q^j*(∏ p ∈ S,p)) : ∃ p : ℕ, p.Prime ∧ 523 ≤ p ∧ p % 6 = 1 ∧ p ∣ a := by
  have large := registered_odd_gt_127 T S hq q2 hk ha tp outer eligible admissible
  have avoid := eligible.2.2.1
  obtain ⟨_,_,points,supply,_,balance⟩ := admissible
  exact ResidualOddChains6070.residual_prime_at_least_523 S ha hq avoid
    (fun p hp => (points p hp).1) supply balance large

end ResidualOddGap6070
