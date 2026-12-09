module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace ResidualThirteenRatio6070

private theorem large_prime_product (T : Finset ℕ) (h : ∀ p ∈ T, 31 ≤ p) :
    31 ^ T.card * (∏ p ∈ T, (1+p)) ≤ 32 ^ T.card * ∏ p ∈ T, p := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p S hps ih =>
    have localFactor : 31 * (1+p) ≤ 32 * p := by
      have := h p (Finset.mem_insert_self _ _)
      omega
    have rest := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    rw [Finset.card_insert_of_notMem hps, Finset.prod_insert hps, Finset.prod_insert hps,
      Nat.pow_succ, Nat.pow_succ]
    calc
      _ = (31 * (1+p)) * (31 ^ S.card * ∏ q ∈ S, (1+q)) := by ac_rfl
      _ ≤ (32 * p) * (32 ^ S.card * ∏ q ∈ S, q) := Nat.mul_le_mul localFactor rest
      _ = _ := by ac_rfl

private theorem large_prime_budget (T : Finset ℕ) (m : ℕ) (card : T.card ≤ m)
    (h : ∀ p ∈ T, 31 ≤ p) :
    31 ^ m * (∏ p ∈ T, (1+p)) ≤ 32 ^ m * ∏ p ∈ T, p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le card
  rw [Nat.pow_add, Nat.pow_add]
  calc
    _ = 31 ^ d * (31 ^ T.card * ∏ p ∈ T, (1+p)) := by ac_rfl
    _ ≤ 32 ^ d * (32 ^ T.card * ∏ p ∈ T, p) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 31 ≤ 32) _) (large_prime_product T h)
    _ = _ := by ac_rfl

private theorem restore_factor (T : Finset ℕ) (c D N : ℕ)
    (tail : D * (∏ p ∈ T.erase c, (1+p)) ≤ N * ∏ p ∈ T.erase c, p) :
    (c * D) * (∏ p ∈ T, (1+p)) ≤ ((1+c) * N) * ∏ p ∈ T, p := by
  by_cases hc : c ∈ T
  · rw [← Finset.insert_erase hc]
    rw [Finset.prod_insert (Finset.notMem_erase _ _), Finset.prod_insert (Finset.notMem_erase _ _)]
    calc
      _ = (c*(1+c)) * (D * ∏ p ∈ T.erase c, (1+p)) := by ac_rfl
      _ ≤ (c*(1+c)) * (N * ∏ p ∈ T.erase c, p) := Nat.mul_le_mul_left _ tail
      _ = _ := by ac_rfl
  · rw [Finset.erase_eq_of_notMem hc] at tail
    calc
      _ = c * (D * ∏ p ∈ T, (1+p)) := by ac_rfl
      _ ≤ (1+c) * (N * ∏ p ∈ T, p) := Nat.mul_le_mul (by omega) tail
      _ = _ := by ac_rfl

private theorem compare_ratios {A B D N : ℕ} (ratio : D*A ≤ N*B) (positive : 0 < D)
    (bound : 100*N ≤ 149*D) : 100*A ≤ 149*B := by
  apply Nat.le_of_mul_le_mul_left (c := D) _ positive
  calc
    _ = 100 * (D*A) := by ac_rfl
    _ ≤ 100 * (N*B) := Nat.mul_le_mul_left _ ratio
    _ = (100*N)*B := by ac_rfl
    _ ≤ (149*D)*B := Nat.mul_le_mul_right _ bound
    _ = _ := by ac_rfl

/-- The product ratio is at most 149/100. The only eligible primes below 31
are 7 and 13, and the factor 8 at prime 7 reduces the remaining binary budget. -/
theorem small_prime_product_ratio (T : Finset ℕ)
    (factors : ∀ p ∈ T, p = 7 ∨ p = 13 ∨ 31 ≤ p)
    (hcard : T.card ≤ 9) (hseven : 7 ∈ T → (T.erase 7).card ≤ 6) :
    100 * (∏ p ∈ T, (1+p)) ≤ 149 * ∏ p ∈ T, p := by
  by_cases seven : 7 ∈ T
  · let S := T.erase 7
    have size : (S.erase 13).card ≤ 6 := Finset.card_erase_le.trans (hseven seven)
    have big (p : ℕ) (hm : p ∈ S.erase 13) : 31 ≤ p := by
      obtain ⟨h13, hS⟩ := Finset.mem_erase.mp hm
      obtain ⟨h7, hT⟩ := Finset.mem_erase.mp hS
      rcases factors p hT with eq7 | eq13 | bound
      · contradiction
      · contradiction
      · exact bound
    have rest := large_prime_budget (S.erase 13) 6 size big
    have full := restore_factor T 7 _ _ (restore_factor S 13 _ _ rest)
    exact compare_ratios full (by decide) (by decide)
  · have size : (T.erase 13).card ≤ 9 := Finset.card_erase_le.trans hcard
    have big (p : ℕ) (hm : p ∈ T.erase 13) : 31 ≤ p := by
      obtain ⟨h13, hT⟩ := Finset.mem_erase.mp hm
      rcases factors p hT with rfl | eq13 | bound
      · exact False.elim (seven hT)
      · contradiction
      · exact bound
    have rest := large_prime_budget (T.erase 13) 9 size big
    exact compare_ratios (restore_factor T 13 _ _ rest) (by decide) (by decide)

/-- The exact exceptional-prime equation at exponent 13 is impossible. -/
theorem core_683_impossible (k : ℕ) (T : Finset ℕ) (hk : 2 ≤ k)
    (factors : ∀ p ∈ T, p = 7 ∨ p = 13 ∨ 31 ≤ p)
    (hcard : T.card ≤ 9) (hseven : 7 ∈ T → (T.erase 7).card ≤ 6)
    (balance : 683 * ((1 + 683^k) * ∏ p ∈ T, (1+p)) =
      1024 * 683^k * ∏ p ∈ T, p) : False := by
  let x := 683 ^ k
  let A := ∏ p ∈ T, (1+p)
  let B := ∏ p ∈ T, p
  change 683 * ((1+x)*A) = 1024*x*B at balance
  have ratio : 100*A ≤ 149*B := small_prime_product_ratio T factors hcard hseven
  have pos : 0 < B := Finset.prod_induction (s := T) (fun p : ℕ => p)
    (fun n => 0 < n) (fun _ _ => Nat.mul_pos) (by decide) (fun p hp => by
      have := factors p hp
      omega)
  have mulBound : (102400*x)*B ≤ (101767*(1+x))*B := calc
    _ = 100 * (1024*x*B) := by change ((100*1024)*x)*B = _; ac_rfl
    _ = 100 * (683*((1+x)*A)) := by rw [balance]
    _ = (683*(1+x))*(100*A) := by ac_rfl
    _ ≤ (683*(1+x))*(149*B) := Nat.mul_le_mul_left _ ratio
    _ = _ := by change _ = ((149*683)*(1+x))*B; ac_rfl
  have ub := Nat.le_of_mul_le_mul_right mulBound pos
  have lb : 466489 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 683) hk
  omega

end ResidualThirteenRatio6070
