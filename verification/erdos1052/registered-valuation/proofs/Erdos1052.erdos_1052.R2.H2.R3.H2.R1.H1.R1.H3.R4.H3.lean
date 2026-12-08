import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4
import Mathlib.Data.Nat.Factorization.Basic

-- Credit: @tharunekam

namespace PrimeSupportCount

/-- Distinct primes supply at most one factor of three in their product. -/
private theorem prime_product_threes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).factorization 3 ≤ 1 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).ne_zero)]
  calc
    ∑ p ∈ S, p.factorization 3 = ∑ p ∈ S, (if p = 3 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [(hS p hp).factorization, Finsupp.single_apply]
    _ ≤ 1 := by
      simp only [Finset.sum_ite_eq']
      split <;> decide

end PrimeSupportCount

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4.H3 := by
  classical
  intro c a S hc _ b u hS hbalance
  refine ⟨?_, fun q _ => Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2⟩
  have hc0 : c ≠ 0 := by
    obtain ⟨j, hj⟩ := hc
    omega
  have hb0 : b ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hc0
  have hprod : (∏ q ∈ S, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq => (hS q hq).1.ne_zero)
  let T := S.filter (fun p => p % 3 = 2)
  have contribution (q : ℕ) (hq : q ∈ T) : 3 ∣ 1 + q := by
    have hmod := (Finset.mem_filter.mp hq).2
    omega
  have fromT : 3 ^ T.card ∣ ∏ q ∈ T, (1 + q) := by
    simpa using Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 3) (fun q => 1 + q) contribution
  have fromS : 3 ^ T.card ∣ ∏ q ∈ S, (1 + q) :=
    fromT.trans (Finset.prod_dvd_prod_of_subset T S (fun q => 1 + q) (Finset.filter_subset ..))
  have fromBalance : 3 ^ T.card ∣ (2 * b) * (∏ q ∈ S, q) := by
    rw [← hbalance]
    exact dvd_mul_of_dvd_right fromS _
  have bound := (Nat.prime_three.pow_dvd_iff_le_factorization
    (mul_ne_zero (mul_ne_zero (by decide) hb0) hprod)).mp fromBalance
  have bval : b.factorization 3 = c.factorization 3 := by
    change (2 ^ a * c).factorization 3 = c.factorization 3
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_apply]
    simp
  rw [Nat.factorization_mul (mul_ne_zero (by decide) hb0) hprod, Finsupp.add_apply,
    Nat.factorization_mul (by decide) hb0, Finsupp.add_apply, Nat.prime_two.factorization,
    Finsupp.single_apply, bval] at bound
  have hval := PrimeSupportCount.prime_product_threes S (fun q hq => (hS q hq).1)
  change T.card ≤ c.factorization 3 + 1
  simp at bound
  omega
