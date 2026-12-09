import Mathlib

namespace Erdos552

open scoped BigOperators

/-- The tight union capacity forces every intermediate inequality to be equality. -/
theorem tight_remote_capacity (a c r d u b : ℝ)
    (hr : r ≤ a - c) (hd : a ≤ d) (hu : u ≤ r)
    (hb : b ≤ c) (h : d = u + b) :
    r = a - c ∧ d = a ∧ u = r ∧ b = c := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Monotonicity of the incidence second-moment ratio, with no division. -/
theorem remote_incidence_ratio (a e b u : ℝ)
    (ha : 0 < a) (he : a ≤ e) (hb : 0 ≤ b)
    (h : e ^ 2 ≤ u * (e + b)) : a ^ 2 ≤ u * (a + b) := by
  have he0 : 0 ≤ e := by linarith
  have hab : 0 ≤ a + b := by linarith
  have hpoly : a ^ 2 * (e + b) ≤ e ^ 2 * (a + b) := by
    have hf := mul_nonneg (sub_nonneg.mpr he)
      (add_nonneg (mul_nonneg (le_of_lt ha) he0)
        (mul_nonneg hb (by linarith : 0 ≤ e + a)))
    nlinarith only [hf]
  have ht : a ^ 2 * (e + b) ≤ (u * (a + b)) * (e + b) := calc
    _ ≤ e ^ 2 * (a + b) := hpoly
    _ ≤ (u * (e + b)) * (a + b) := mul_le_mul_of_nonneg_right h hab
    _ = _ := by ring
  exact le_of_mul_le_mul_right ht (by linarith)

/-- High-degree vertices need a large union of original neighborhoods. -/
theorem tight_remote_high_degree_mass (k m e u : ℝ)
    (hk : 0 < k) (hm : 1 ≤ m)
    (he : m * (k + 1) ≤ e)
    (h : e ^ 2 ≤ u * (e + m * (m - 1))) :
    m * (k + 1)^2 ≤ u * (k + m) := by
  have hm0 : 0 < m := by linarith
  have h1 := remote_incidence_ratio (m * (k + 1)) e (m * (m - 1)) u
    (mul_pos hm0 (by linarith)) he (mul_nonneg (le_of_lt hm0) (by linarith)) h
  have ht : (m * (k + 1)^2) * m ≤ (u * (k + m)) * m := calc
    _ = (m * (k + 1))^2 := by ring
    _ ≤ u * (m * (k + 1) + m * (m - 1)) := h1
    _ = _ := by ring
  exact le_of_mul_le_mul_right ht hm0

/-- Exact squared residual from the three row moments. -/
theorem remote_residual_row_energy {ι : Type*} [Fintype ι]
    (l m : ι → ℝ) (r d p q : ℝ)
    (hl : ∀ i, l i ^ 2 = l i)
    (hr : ∑ i, l i = r)
    (hp : ∑ i, l i * m i = d - p)
    (hq : ∑ i, m i ^ 2 = d + 2*q) :
    ∑ i, (l i - m i)^2 = r - d + 2*p + 2*q := by
  classical
  calc
    _ = ∑ i, (l i ^ 2 - 2*(l i*m i) + m i ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = r - d + 2*p + 2*q := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hl, hr, hp, hq] <;> ring

end Erdos552

#print axioms Erdos552.tight_remote_capacity
#print axioms Erdos552.remote_incidence_ratio
#print axioms Erdos552.tight_remote_high_degree_mass
#print axioms Erdos552.remote_residual_row_energy
