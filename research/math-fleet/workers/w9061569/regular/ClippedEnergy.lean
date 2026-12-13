import Mathlib

namespace Erdos552

theorem clipped_energy_split (f gamma : ℝ) :
    min f gamma = f - max 0 (f - gamma) := by
  by_cases h : f ≤ gamma
  · rw [min_eq_left h, max_eq_left (by linarith : f - gamma ≤ 0)]
    ring
  · rw [min_eq_right (le_of_not_ge h), max_eq_right (by linarith : 0 ≤ f - gamma)]
    ring

theorem clipped_energy_distance {ι : Type*} [Fintype ι]
    (t w : ι → ℝ) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) :
    (∑ i, (t i ^ 2 + (1 - w i) - 2 * t i * (1 - w i))) ≤
      ∑ i, (1 - w i - t i + 2 * t i * w i) := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  nlinarith [mul_nonneg (ht0 i) (sub_nonneg.mpr (ht1 i))]

theorem clipped_energy_commutator_entry (a : ℝ) (hi hj : Bool) :
    (a * (if hj then 1 else 0) - (if hi then 1 else 0) * a)^2 =
      if hi = hj then 0 else a^2 := by
  cases hi <;> cases hj <;> simp <;> ring

theorem clipped_energy_ledger (p x b tau excess dist k : ℝ)
    (hb : b ≤ p * (1/2 - x)) (htau : tau = 3/2 - 2*x)
    (hd : dist ≤ 1-p-tau+excess+2*b)
    (hc : k*p*(1-p) ≤ dist) :
    1/2 - 2*x + 2*p*x + k*p*(1-p) ≤ excess := by
  linarith

theorem clipped_energy_scalar_gap (p x k : ℝ)
    (hx : 0 ≤ x) (hxp : x ≤ p) (hp : p ≤ 1)
    (hk : 0 ≤ k) (hk2 : k ≤ 2) :
    k/4 ≤ 1/2 - 2*x + 2*p*x + k*p*(1-p) := by
  have h1 : 0 ≤ 2*x+k*(1-p-x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk2) hx,
      mul_nonneg hk (sub_nonneg.mpr hp)]
  have h2 := mul_nonneg (sub_nonneg.mpr hxp) h1
  have h3 := mul_nonneg (sub_nonneg.mpr hk2) (sq_nonneg (x-1/2))
  nlinarith

theorem clipped_energy_threshold (f eps : ℝ) (he : 0 ≤ eps) :
    max 0 (f-1) ≤ max 0 (f-(1+eps)) + eps := by
  apply max_le
  · have h := le_max_left 0 (f-(1+eps))
    linarith
  · have h := le_max_right 0 (f-(1+eps))
    linarith

theorem clipped_energy_exception_budget (k excess good bad : ℝ)
    (h : k/4 ≤ excess) (hs : excess ≤ good+bad) (hg : good ≤ 0) :
    k/4 ≤ bad := by
  linarith

end Erdos552

#print axioms Erdos552.clipped_energy_split
#print axioms Erdos552.clipped_energy_distance
#print axioms Erdos552.clipped_energy_commutator_entry
#print axioms Erdos552.clipped_energy_ledger
#print axioms Erdos552.clipped_energy_scalar_gap
#print axioms Erdos552.clipped_energy_threshold
#print axioms Erdos552.clipped_energy_exception_budget
