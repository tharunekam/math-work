import OMAReductions.R_oeis_a257926_R1

namespace A257926Finite

open OMA.S_oeis_a257926

private theorem atCount {i p : ℕ} (hp : p.Prime)
    (hc : Nat.count Nat.Prime p = i - 1) : prime i = p := by
  unfold prime
  rw [← hc]
  exact Nat.nth_count hp

private theorem prime_3 : prime 2 = 3 := atCount (by decide +kernel) (by decide +kernel)

private theorem prime_5 : prime 3 = 5 := atCount (by decide +kernel) (by decide +kernel)

private theorem prime_13 : prime 6 = 13 := atCount (by decide +kernel) (by decide +kernel)

private theorem prime_7 : prime 4 = 7 := atCount (by decide +kernel) (by decide +kernel)

private theorem prime_19 : prime 8 = 19 := atCount (by decide +kernel) (by decide +kernel)

private theorem prime_23 : prime 9 = 23 := atCount (by decide +kernel) (by decide +kernel)

private theorem prime_113 : prime 30 = 113 := atCount (by decide +kernel) (by decide +kernel)

private theorem prime_131 : prime 32 = 131 := atCount (by decide +kernel) (by decide +kernel)

theorem first_four (n : ℕ) (hn : 1 ≤ n) (hm : n ≤ 4) : ∃ k i j : ℕ,
    1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k * n) + 2 = prime (i * n) * prime (j * n) := by
  interval_cases n
  · refine ⟨6, 2, 3, by decide, by decide, by decide, ?_⟩
    change prime 6 + 2 = prime 2 * prime 3
    rw [prime_13, prime_3, prime_5]
  · refine ⟨4, 1, 2, by decide, by decide, by decide, ?_⟩
    change prime 8 + 2 = prime 2 * prime 4
    rw [prime_19, prime_3, prime_7]
  · refine ⟨10, 1, 3, by decide, by decide, by decide, ?_⟩
    change prime 30 + 2 = prime 3 * prime 9
    rw [prime_113, prime_5, prime_23]
  · refine ⟨8, 1, 2, by decide, by decide, by decide, ?_⟩
    change prime 32 + 2 = prime 4 * prime 8
    rw [prime_131, prime_7, prime_19]

end A257926Finite
