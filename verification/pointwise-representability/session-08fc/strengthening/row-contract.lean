import lemmas.SunRowNorm08fc

namespace SunRowNorm08fcContract

theorem norm_of_small_shared_factor {h r T : ℕ} (hh : 0 < h) (ht : 0 < T)
    (screen : 0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
      ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r)
    (total : ∃ x y : ℕ, h * (r * T) = x ^ 2 + y ^ 2)
    (small : h * Nat.gcd r T < 86434013) : ∃ x y : ℕ, r = x ^ 2 + y ^ 2 :=
  SunRowNorm08fc.norm_of_small_shared_factor hh ht screen total small

theorem norm_of_product_norm {r T : ℕ} (ht : 0 < T)
    (screen : 0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
      ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r)
    (total : ∃ x y : ℕ, r * T = x ^ 2 + y ^ 2)
    (small : Nat.gcd r T < 86434013) : ∃ x y : ℕ, r = x ^ 2 + y ^ 2 :=
  SunRowNorm08fc.norm_of_product_norm ht screen total small

theorem member_norm_of_small_shared_factor (S : Finset ℕ) {h r : ℕ}
    (hr : r ∈ S) (hh : 0 < h)
    (screen : 0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
      ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r)
    (positive : ∀ s ∈ S.erase r, 0 < s)
    (total : ∃ x y : ℕ, h * (∏ s ∈ S, s) = x ^ 2 + y ^ 2)
    (small : h * Nat.gcd r (∏ s ∈ S.erase r, s) < 86434013) :
    ∃ x y : ℕ, r = x ^ 2 + y ^ 2 :=
  SunRowNorm08fc.member_norm_of_small_shared_factor S hr hh screen positive total small

theorem all_norm_of_small_shared_factors (S : Finset ℕ) {h : ℕ} (hh : 0 < h)
    (screens : ∀ r ∈ S,
      0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
      ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r)
    (total : ∃ x y : ℕ, h * (∏ r ∈ S, r) = x ^ 2 + y ^ 2)
    (small : ∀ r ∈ S, h * Nat.gcd r (∏ s ∈ S.erase r, s) < 86434013) :
    ∀ r ∈ S, ∃ x y : ℕ, r = x ^ 2 + y ^ 2 :=
  SunRowNorm08fc.all_norm_of_small_shared_factors S hh screens total small

end SunRowNorm08fcContract
