import lemmas.SunProductApplication08fc

/-!
# Independent expanded type contracts for the product application

Session sess-20261211-2258-08fc. The finite screen, residual witness,
two-square norm and original four-square representation are stated in full.
Only the original pinned numerical constants `period` and
`survivorLowerBound` retain their names.
-/

namespace SunProductApplication08fcContract

open SunPeelingCertificateA639 (period survivorLowerBound)

theorem witness_screened {n M t J a c r : ℕ}
    (w : 0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
      (∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r) ∧
      ∃ b d : ℕ, t + 1 ≤ b ∧ b ≤ (M + 1) * t ∧ d < 9 * J ∧
        n = r + 4 ^ a * 9 ^ b + 4 ^ c * 25 ^ d) :
    0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
      ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r :=
  SunProductApplication08fc.witness_screened (n := n) (M := M) (t := t)
    (J := J) (a := a) (c := c) w

theorem witness_norm_represents {n M t J a c r : ℕ}
    (w : 0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
      (∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r) ∧
      ∃ b d : ℕ, t + 1 ≤ b ∧ b ≤ (M + 1) * t ∧ d < 9 * J ∧
        n = r + 4 ^ a * 9 ^ b + 4 ^ c * 25 ^ d)
    (hnorm : ∃ x y : ℕ, r = x ^ 2 + y ^ 2) :
    ∃ a' b' c' d' x y : ℕ,
      n = (2 ^ a' * 3 ^ b') ^ 2 + (2 ^ c' * 5 ^ d') ^ 2 + x ^ 2 + y ^ 2 :=
  SunProductApplication08fc.witness_norm_represents (n := n) (M := M) (t := t)
    (J := J) (a := a) (c := c) w hnorm

theorem represents_of_product_certificate {n M t J a c h : ℕ} (S : Finset ℕ)
    (witnesses : ∀ r ∈ S,
      0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
      (∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r) ∧
      ∃ b d : ℕ, t + 1 ≤ b ∧ b ≤ (M + 1) * t ∧ d < 9 * J ∧
        n = r + 4 ^ a * 9 ^ b + 4 ^ c * 25 ^ d)
    (hh : 0 < h) (total : ∃ x y : ℕ, h * (∏ r ∈ S, r) = x ^ 2 + y ^ 2)
    (small :
      h * (∏ r ∈ S, Nat.gcd r (∏ s ∈ S.erase r, s)) < 86434013 ^ S.card) :
    ∃ a' b' c' d' x y : ℕ,
      n = (2 ^ a' * 3 ^ b') ^ 2 + (2 ^ c' * 5 ^ d') ^ 2 + x ^ 2 + y ^ 2 :=
  SunProductApplication08fc.represents_of_product_certificate
    (n := n) (M := M) (t := t) (J := J) (a := a) (c := c) S
    witnesses hh total small

theorem counterexample_subset_budget {n M t J a c h : ℕ} (rs S : Finset ℕ)
    (witnesses : ∀ r ∈ rs,
      0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
      (∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r) ∧
      ∃ b d : ℕ, t + 1 ≤ b ∧ b ≤ (M + 1) * t ∧ d < 9 * J ∧
        n = r + 4 ^ a * 9 ^ b + 4 ^ c * 25 ^ d)
    (bad : ¬ ∃ a' b' c' d' x y : ℕ,
      n = (2 ^ a' * 3 ^ b') ^ 2 + (2 ^ c' * 5 ^ d') ^ 2 + x ^ 2 + y ^ 2)
    (subset : S ⊆ rs) (hh : 0 < h)
    (total : ∃ x y : ℕ, h * (∏ r ∈ S, r) = x ^ 2 + y ^ 2) :
    86434013 ^ S.card ≤ h * (∏ r ∈ S, Nat.gcd r (∏ s ∈ S.erase r, s)) :=
  SunProductApplication08fc.counterexample_subset_budget
    (n := n) (M := M) (t := t) (J := J) (a := a) (c := c) rs S
    witnesses bad subset hh total

theorem wide_counterexample_budget {n t : ℕ} (ht : 1 ≤ t) (h4 : ¬ 4 ∣ n)
    (hsize : 8 * 9 ^ ((period + 1) * t) < n)
    (bad : ¬ ∃ a' b' c' d' x y : ℕ,
      n = (2 ^ a' * 3 ^ b') ^ 2 + (2 ^ c' * 5 ^ d') ^ 2 + x ^ 2 + y ^ 2) :
    ∃ a c : ℕ, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : Finset ℕ,
      rs.card = (16 * (((period + 1) * t) / 211)) *
        ((if n % 3 = 1 then 2 else 9) * (t * survivorLowerBound - (676 - t))) ∧
      (∀ r ∈ rs,
        0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
        (∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r) ∧
        ∃ b d : ℕ, t + 1 ≤ b ∧ b ≤ (period + 1) * t ∧
          d < 9 * (16 * (((period + 1) * t) / 211)) ∧
          n = r + 4 ^ a * 9 ^ b + 4 ^ c * 25 ^ d) ∧
      ∀ S : Finset ℕ, S ⊆ rs → ∀ h : ℕ, 0 < h →
        (∃ x y : ℕ, h * (∏ r ∈ S, r) = x ^ 2 + y ^ 2) →
        86434013 ^ S.card ≤ h * (∏ r ∈ S, Nat.gcd r (∏ s ∈ S.erase r, s)) :=
  SunProductApplication08fc.wide_counterexample_budget ht h4 hsize bad

end SunProductApplication08fcContract
