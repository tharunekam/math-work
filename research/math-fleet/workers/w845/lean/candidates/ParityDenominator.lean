import OMAStatements.S_mo_151173
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum

/-! The characteristic-two period argument for MO 151173 follows @i-kacba.
This certificate works in the polynomial ring and specializes at its indeterminate. -/
namespace MathFleet.W845.ParityPeriod

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem denominator_divides : ∀ x : Polynomial (ZMod 2), (∏ k ∈ Finset.Icc 1 9, (1 - x ^ k)) ∣ 1 - x ^ 10080 := by
  classical
  intro x
  let S := 1 - x ^ 315
  have oddFactor (d : ℕ) (hd : d ∣ 315) : 1 - x ^ d ∣ S := by
    obtain ⟨k, hk⟩ := hd
    change 1 - x ^ d ∣ 1 - x ^ 315
    rw [hk, pow_mul]
    exact one_sub_dvd_one_sub_pow (x ^ d) k
  have frobenius (d k : ℕ) :
      (1 - x ^ d) ^ (2 ^ k) = 1 - x ^ (d * (2 ^ k)) := by
    simpa only [one_pow, ← pow_mul] using
      (sub_pow_char_pow (p := 2) (1 : Polynomial (ZMod 2)) (x ^ d) k)
  have h2 : (1 - x) ^ 2 = 1 - x ^ 2 := by simpa only [pow_one] using frobenius 1 1
  have h4 : (1 - x) ^ 4 = 1 - x ^ 4 := by
    have h := frobenius 1 2
    rw [show (2 : ℕ) ^ 2 = 4 by decide, Nat.one_mul, pow_one] at h
    exact h
  have h8 : (1 - x) ^ 8 = 1 - x ^ 8 := by
    have h := frobenius 1 3
    rw [show (2 : ℕ) ^ 3 = 8 by decide, Nat.one_mul, pow_one] at h
    exact h
  have h6 : (1 - x ^ 3) ^ 2 = 1 - x ^ 6 := by exact frobenius 3 1
  have hfinal : S ^ 32 = 1 - x ^ 10080 := by
    have h := frobenius 315 5
    rw [show (2 : ℕ) ^ 5 = 32 by decide, show (315 : ℕ) * 32 = 10080 by decide] at h
    exact h
  have grouped : (∏ k ∈ Finset.Icc 1 9, (1 - x ^ k)) =
      (1-x)^15 * (1-x^3)^3 * (1-x^5) * (1-x^7) * (1-x^9) := by
    rw [show Finset.Icc 1 9 = ({1,2,3,4,5,6,7,8,9} : Finset ℕ) by decide]
    rw [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ))]
    rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6, 7, 8, 9} : Finset ℕ))]
    rw [Finset.prod_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6, 7, 8, 9} : Finset ℕ))]
    rw [Finset.prod_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7, 8, 9} : Finset ℕ))]
    rw [Finset.prod_insert (by decide : (5 : ℕ) ∉ ({6, 7, 8, 9} : Finset ℕ))]
    rw [Finset.prod_insert (by decide : (6 : ℕ) ∉ ({7, 8, 9} : Finset ℕ))]
    rw [Finset.prod_insert (by decide : (7 : ℕ) ∉ ({8, 9} : Finset ℕ))]
    rw [Finset.prod_insert (by decide : (8 : ℕ) ∉ ({9} : Finset ℕ))]
    rw [Finset.prod_singleton]
    simp only [pow_one, ← h2, ← h4, ← h6, ← h8]
    ring
  have h₁ : 1 - x ∣ S := by simpa only [pow_one] using oddFactor 1 (by decide)
  have h₃ := oddFactor 3 (by decide)
  have h₅ := oddFactor 5 (by decide)
  have h₇ := oddFactor 7 (by decide)
  have h₉ := oddFactor 9 (by decide)
  have product := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ 15) (pow_dvd_pow_of_dvd h₃ 3)) h₅) h₇) h₉
  have combine : S ^ 15 * S ^ 3 * S * S * S = S ^ 21 := by ring
  rw [combine] at product
  rw [grouped, ← hfinal]
  exact product.trans (pow_dvd_pow S (by decide : 21 ≤ 32))

end MathFleet.W845.ParityPeriod