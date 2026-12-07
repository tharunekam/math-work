import W9061584.VerifySound

namespace W9061584.Search

open W9061584.Sorted
open ArithmeticFunction

theorem sigma_three (e : ℕ) : sigma 1 (3^e) = (3*3^e-1)/2 := by
  have h := sigma_prime_pow_mul_pred_add_one Nat.prime_three e
  rw [pow_succ] at h
  norm_num at h
  omega

theorem initial_before {ps : List ℕ} (hl : ∀ q ∈ ps, 7 ≤ q) :
    ∀ k < 3, ∀ q ∈ ps, primeAt k < q := by
  intro k hk q hq
  have hq' := hl q hq
  interval_cases k <;> exact lt_of_lt_of_le (by decide +kernel) hq'

theorem canonical_case (table : ∀ p, p.Prime → PrimeBarrier p) (branch : EveryBranch)
    (checked : ∀ e, 3 ≤ e → e ≤ 44 → checkExponent e = true)
    {n : ℕ} (P : Problem n) (odd : Odd n) (hc : n.primeFactors.card=10)
    (he : 3 ≤ n.factorization 3) (h5 : ¬5 ∣ n) (hm : sigma 1 n - 2*n ∈ goals) :
    n.Pseudoperfect := by
  obtain ⟨ps,h,hlen,hl⟩ := initial_state P odd hc he h5
  have ht := tailFactors_of_list ps h.sorted h.prime h.odd hl h.exp
  have hr := ht.bounds.1
  rw [hlen] at hr
  have hag : 62 < numProd n ps := lt_of_lt_of_le (by decide : 62 < 7^9) hr
  have hone : 1 ≤ 3^n.factorization 3 := Nat.one_le_pow _ _ (by decide)
  have hlarge : 62 < n := by
    rw [h.eq_mul]
    exact hag.trans_le (by simpa using Nat.mul_le_mul_right (numProd n ps) hone)
  have h27 : 27 ∣ n := (pow_dvd_pow 3 he).trans (Nat.ordProj_dvd n 3)
  have hs : sigma 1 n = 2*n+(sigma 1 n-2*n) := by have := P.abund; omega
  have ok := checked (n.factorization 3) he (root_exponent_bound P)
  apply verify_sound table branch P hs hm hlarge h27 h (initial_before hl) hm
  rw [hlen,sigma_three]
  exact ok

end W9061584.Search
