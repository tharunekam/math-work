import Common
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace A070251

/-- Every prime in the product has room for a nontrivial divisor of the input. -/
theorem prime_factor_has_cofactor {n p : ℕ} (hp : Nat.Prime p) (hpa : p ∣ a n) :
    ∃ d : ℕ, 2 ≤ d ∧ d ∣ n ∧ p * d ≤ n := by
  change p ∣ (S n).prod (fun k => k) at hpa
  obtain ⟨k, hk, hpk⟩ := hp.prime.exists_mem_finset_dvd hpa
  obtain ⟨⟨hkpos, hkn⟩, hgcd, hknot⟩ := mem_S.mp hk
  by_cases hpn : p ∣ n
  · obtain ⟨d, hnd⟩ := hpn
    have hd0 : d ≠ 0 := by
      intro h
      simp only [h, Nat.mul_zero] at hnd
      omega
    have hd1 : d ≠ 1 := by
      intro h
      have hnp : n = p := by simpa only [h, Nat.mul_one] using hnd
      have hpkle : p ≤ k := Nat.le_of_dvd (by omega) hpk
      have hkp : k = p := by omega
      apply hknot
      rw [hkp, hnp]
    refine ⟨d, by omega, ?_, le_of_eq hnd.symm⟩
    exact ⟨p, by simpa only [Nat.mul_comm] using hnd⟩
  · refine ⟨Nat.gcd k n, by omega, Nat.gcd_dvd_right k n, ?_⟩
    have hcop : Nat.Coprime p (Nat.gcd k n) := hp.coprime_iff_not_dvd.mpr
      (fun h => hpn (h.trans (Nat.gcd_dvd_right k n)))
    have hprod : p * Nat.gcd k n ∣ k :=
      hcop.mul_dvd_of_dvd_of_dvd hpk (Nat.gcd_dvd_left k n)
    exact (Nat.le_of_dvd (by omega) hprod).trans hkn

/-- A smaller prime cannot be missing from the prime divisors of an unrelated factorial. -/
theorem prime_support_downward {n p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hqp : q < p) (hpa : p ∣ a n) : q ∣ a n := by
  obtain ⟨d, hd, hdn, hpd⟩ := prime_factor_has_cofactor hp hpa
  by_cases hqn : q ∣ n
  · have hn2q : 2 * q < n := by nlinarith
    have hsub : q ∣ n - q := Nat.dvd_sub hqn (dvd_refl q)
    have hmem : n - q ∈ S n :=
      mem_of_large_factor hq.two_le hqn hsub (by have := hq.two_le; omega) (by omega)
    exact hsub.trans (factor_dvd hmem)
  · have hdq : 0 < d * q := Nat.mul_pos (by omega) hq.pos
    have hmem : d * q ∈ S n := by
      refine mem_S.mpr ⟨⟨by omega, ?_⟩, ?_, ?_⟩
      · nlinarith
      · have hdg : d ∣ Nat.gcd (d * q) n :=
          Nat.dvd_gcd (dvd_mul_right d q) hdn
        exact lt_of_lt_of_le (by omega : 1 < d)
          (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n hdq) hdg)
      · exact fun h => hqn ((dvd_mul_left q d).trans h)
    exact (dvd_mul_left q d).trans (factor_dvd hmem)

/-- The defining product is positive, including its empty cases. -/
theorem a_pos (n : ℕ) : 0 < a n := by
  apply Finset.prod_pos
  intro k hk
  have := (mem_S.mp hk).1.1
  omega

/-- The prime divisors form an initial segment of the primes: the A055932 conjecture. -/
theorem prime_support_initial_segment (n : ℕ) :
    0 < a n ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → q ≤ p → p ∣ a n → q ∣ a n := by
  refine ⟨a_pos n, ?_⟩
  intro p q hp hq hqp hpa
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · exact hpa
  · exact prime_support_downward hp hq hlt hpa

end A070251
