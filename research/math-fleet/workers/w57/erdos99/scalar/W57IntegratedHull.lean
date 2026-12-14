import Mathlib

namespace W57.IntegratedHull

theorem defect_pair_bound (k K : ℝ) (hk : 3 ≤ k) (hkK : k ≤ K) :
    4 * (k*(k-1)/2) ≤ (K+3)*(2*k-4) := by
  have h₁ : 0 ≤ (K-k)*(k-2) :=
    mul_nonneg (sub_nonneg.mpr hkK) (by linarith)
  have h₂ : 0 ≤ 2*(k-3) := by linarith
  nlinarith only [h₁, h₂]

theorem aggregate_defect_bound (r f Q K C : ℝ)
    (h₁ : r*f ≤ C) (h₂ : 4*C ≤ (K+3)*Q) :
    4*r*f ≤ (K+3)*Q := by linarith

theorem quadratic_defect_bound (D r f Q K : ℝ)
    (hD : 0 ≤ D) (hr : D ≤ r) (hf : r/6 ≤ f)
    (h : 4*r*f ≤ (K+3)*Q) :
    2*D^2/3 ≤ (K+3)*Q := by
  have hr0 : 0 ≤ r := hD.trans hr
  have h₁ : 0 ≤ r*(f-r/6) := mul_nonneg hr0 (sub_nonneg.mpr hf)
  have h₂ : 0 ≤ (r-D)*(r+D) :=
    mul_nonneg (sub_nonneg.mpr hr) (add_nonneg hr0 hD)
  nlinarith only [h₁, h₂, h]

theorem macroscopic_face (D Q K c : ℝ)
    (hD : 0 < D) (hc : 0 < c) (hK : 0 ≤ K+3)
    (hQ : Q ≤ c*D) (h : 2*D^2/3 ≤ (K+3)*Q) :
    2*D/(3*c) ≤ K+3 := by
  have h₁ := mul_le_mul_of_nonneg_left hQ hK
  have h₂ : 2*D^2/3 ≤ (K+3)*(c*D) := h.trans h₁
  apply (div_le_iff₀ (by positivity : 0 < 3*c)).2
  by_contra! hbad
  have h₃ : 0 < D*(2*D-(K+3)*(3*c)) :=
    mul_pos hD (sub_pos.mpr hbad)
  nlinarith only [h₂, h₃]

theorem positive_pair_variance (p q x y : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hne : x ≠ y) :
    0 < p*q*(x-y)^2 := by
  exact mul_pos (mul_pos hp hq) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

end W57.IntegratedHull
