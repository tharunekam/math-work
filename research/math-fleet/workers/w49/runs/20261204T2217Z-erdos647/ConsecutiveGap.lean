import WheelCover

/-! A positive multiple of `d` has at least as many divisors as `d`. It therefore
violates the predecessor budget at each of the next `d.divisors.card - 3`
endpoints. Every interval of length `d` contains such a multiple. -/

namespace W49.ConsecutiveGap

open W49.FrontierWheelMath (Good good_iff_shift)

/-- A single positive multiple witnesses failure at every indicated offset. -/
theorem rejects_after_multiple {d m k : ℕ} (hm : 0 < m) (divides : d ∣ m)
    (hk : 0 < k) (length : k ≤ d.divisors.card - 3) : ¬ Good (m+k) := by
  intro good
  have count : d.divisors.card ≤ m.divisors.card :=
    Finset.card_le_card (Nat.divisors_subset_of_dvd hm.ne' divides)
  have budget := (good_iff_shift (m+k)).mp good k hk (by omega)
  have predecessor : m+k-k = m := by omega
  rw [predecessor, ArithmeticFunction.sigma_zero_apply] at budget
  omega

/-- After any base `B`, the next multiple of `d` starts a consecutive run of
rejected endpoints. The last endpoint is at most `B + d + (d.divisors.card - 3)`. -/
theorem rejected_run_after_base (B d : ℕ) (hd : 0 < d) :
    ∃ m : ℕ, B < m ∧ m ≤ B+d ∧ d ∣ m ∧
      ∀ k : ℕ, 0 < k → k ≤ d.divisors.card-3 → ¬ Good (m+k) := by
  let m := d*(B/d+1)
  have eq : m = d*(B/d)+d := by simp only [m, Nat.mul_add, Nat.mul_one]
  have rem := Nat.mod_lt B hd
  have decomp := Nat.mod_add_div B d
  have after : B < m := by omega
  have divides : d ∣ m := ⟨B/d+1, rfl⟩
  exact ⟨m, after, by omega, divides, fun _ hk length =>
    rejects_after_multiple (by omega) divides hk length⟩

/-- For any requested length `L`, every base has a run of `L` consecutive
rejected endpoints starting after some `m ≤ B + 2^(L+2)`. -/
theorem arbitrarily_long_rejected_intervals (B L : ℕ) :
    ∃ m : ℕ, B < m ∧ m ≤ B+2^(L+2) ∧
      ∀ n : ℕ, m < n → n ≤ m+L → ¬ Good n := by
  have count : ((2 : ℕ)^(L+2)).divisors.card = L+3 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two]
  obtain ⟨m, after, near, _, rejects⟩ := rejected_run_after_base B (2^(L+2)) (by positivity)
  refine ⟨m, after, near, ?_⟩
  intro n lower upper
  have offset : n-m ≤ ((2 : ℕ)^(L+2)).divisors.card-3 := by rw [count]; omega
  have bad := rejects (n-m) (by omega) offset
  have eq : m+(n-m) = n := by omega
  rwa [eq] at bad

#print axioms W49.ConsecutiveGap.rejects_after_multiple
#print axioms W49.ConsecutiveGap.rejected_run_after_base
#print axioms W49.ConsecutiveGap.arbitrarily_long_rejected_intervals

end W49.ConsecutiveGap

namespace W49.ConsecutiveGap

open ArithmeticFunction.sigma
open W49.FrontierWheelMath (Good)

private theorem count_step {p e q c : ℕ} (prime : p.Prime) (cop : (p^e).Coprime q)
    (count : σ 0 q = c) : σ 0 (p^e*q) = (e+1)*c := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop,
    ArithmeticFunction.sigma_zero_apply_prime_pow prime, count]

private theorem count_720720 : σ 0 720720 = 240 := by
  apply count_step (p := 2) (e := 4) (q := 45045) (c := 48) (by decide) (by decide)
  apply count_step (p := 3) (e := 2) (q := 5005) (c := 16) (by decide) (by decide)
  apply count_step (p := 5) (e := 1) (q := 1001) (c := 8) (by decide) (by decide)
  apply count_step (p := 7) (e := 1) (q := 143) (c := 4) (by decide) (by decide)
  apply count_step (p := 11) (e := 1) (q := 13) (c := 2) (by decide) (by decide)
  exact ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) (p := 13) (by decide)

/-- After each base `B`, a multiple of 720720 in the next 720720 integers
witnesses failure at all 237 immediately following endpoints. -/
theorem gap_237 (B : ℕ) :
    ∃ m : ℕ, B < m ∧ m ≤ B+720720 ∧ 720720 ∣ m ∧
      ∀ n : ℕ, m < n → n ≤ m+237 → ¬ Good n := by
  have card : (720720 : ℕ).divisors.card = 240 := by
    rw [← ArithmeticFunction.sigma_zero_apply]
    exact count_720720
  obtain ⟨m, after, near, multiple, rejects⟩ := rejected_run_after_base B 720720 (by decide)
  refine ⟨m, after, near, multiple, ?_⟩
  intro n lower upper
  have offset : n-m ≤ (720720 : ℕ).divisors.card-3 := by rw [card]; omega
  have bad := rejects (n-m) (by omega) offset
  have eq : m+(n-m) = n := by omega
  rwa [eq] at bad

#print axioms W49.ConsecutiveGap.gap_237

end W49.ConsecutiveGap
