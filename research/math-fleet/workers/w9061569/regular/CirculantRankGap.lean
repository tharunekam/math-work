import Mathlib

namespace Erdos552

theorem circulant_centered_mean_bound (N m V : ℝ)
    (hN : 0 ≤ N) (hm : 0 ≤ m) (hmhalf : m ≤ 1 / 2)
    (hV : N * m * (1 - m) ≤ V) :
    N * m ≤ 2 * V := by
  have h₁ : 0 ≤ N * m := mul_nonneg hN hm
  have h₂ : 0 ≤ 1 - 2 * m := by linarith
  nlinarith [mul_nonneg h₁ h₂]

theorem circulant_small_variance_mass (N V S T U k : ℝ)
    (hN : 0 < N) (hV : 0 ≤ V) (hS : 0 ≤ S)
    (hSV : S ≤ 2 * V) (hT : T ≤ V + S^2 / N)
    (hsmall : V < U) (hsize : U + (2 * U)^2 / N ≤ k) :
    T < k := by
  have hU : 0 < U := lt_of_le_of_lt hV hsmall
  have hsu : S < 2 * U := by linarith
  have hsum : 0 < 2 * U + S := by linarith
  have hsquare : S^2 < (2 * U)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hsu) hsum]
  have hdiv := div_lt_div_of_pos_right hsquare hN
  linarith

theorem circulant_signed_pair_bound (k p n : ℝ)
    (hp : 0 ≤ p) (hn : 0 ≤ n) (hpk : p ≤ k) (hnk : n ≤ k) :
    k * (p + n) - 2 * p * n ≥ k * |p - n| := by
  by_cases h : n ≤ p
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hpk)]
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge h)))]
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hnk)]

theorem circulant_rounding_variance (r : ℝ) :
    r * (1 - r) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (r - 1 / 2)]

theorem circulant_size_normalization (N k : ℝ)
    (hN : 0 < N) (hk : 0 < k)
    (hsize : 3 * N * (k + 3) ≤ 4 * k^3) :
    3 * N / (4 * k) + (2 * (3 * N / (4 * k)))^2 / N ≤ k := by
  have heq : 3 * N / (4 * k) + (2 * (3 * N / (4 * k)))^2 / N =
      (3 * N * (k + 3)) / (4 * k^2) := by
    field_simp [ne_of_gt hN, ne_of_gt hk]
    <;> ring
  rw [heq]
  apply (div_le_iff₀ (by positivity : 0 < 4 * k^2)).2
  calc
    3 * N * (k + 3) ≤ 4 * k^3 := hsize
    _ = k * (4 * k^2) := by ring

end Erdos552

#print axioms Erdos552.circulant_centered_mean_bound
#print axioms Erdos552.circulant_small_variance_mass
#print axioms Erdos552.circulant_signed_pair_bound
#print axioms Erdos552.circulant_rounding_variance
#print axioms Erdos552.circulant_size_normalization
