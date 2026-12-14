import Mathlib

open scoped BigOperators
namespace Erdos552

theorem dense_far_disjoint_sum {ι : Type*} (s : Finset ι)
    (a b r : ι → ℝ)
    (hdisj : ∀ i ∈ s, a i = 0 ∨ b i = 0)
    (ha : ∀ i ∈ s, a i ≤ r i)
    (hb : ∀ i ∈ s, b i ≤ r i) :
    (∑ i ∈ s, a i)+(∑ i ∈ s, b i) ≤ ∑ i ∈ s, r i := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rcases hdisj i hi with h | h
  · simpa [h] using hb i hi
  · simpa [h] using ha i hi

theorem dense_far_binary_zero_debit (p q : ℤ)
    (hl : -1 ≤ p-q) (hu : p-q ≤ 1) :
    (p-q)^2 / 2 = 0 := by
  have h : p-q = -1 ∨ p-q = 0 ∨ p-q = 1 := by omega
  rcases h with h | h | h <;> rw [h] <;> norm_num

theorem dense_far_uniform_gap (f z Q : ℝ) (k K : ℤ)
    (hf : 0 < f) (hz : 0 ≤ z) (hk : k ≤ K)
    (hc : z^2 ≤ f*Q) :
    z^2/f-(2*(K:ℝ)+3)*z ≤
      Q-(2*(k:ℝ)+3)*z+((k:ℝ)+1)*((k:ℝ)+2)*f := by
  have hq : z^2/f ≤ Q := (div_le_iff₀ hf).2 (by simpa [mul_comm] using hc)
  have hkk : (k:ℝ) ≤ (K:ℝ) := by exact_mod_cast hk
  have hp : 0 ≤ (k+1)*(k+2) := by
    by_cases h : k ≤ -2
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hp' : 0 ≤ ((k:ℝ)+1)*((k:ℝ)+2) := by exact_mod_cast hp
  nlinarith [mul_nonneg (sub_nonneg.mpr hkk) hz, mul_nonneg hp' (le_of_lt hf)]

theorem dense_far_fractional_lower (q E0 E1 D : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h0 : D ≤ E0) (h1 : D ≤ E1) :
    D ≤ (1-q)*E0+q*E1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr h0),
    mul_nonneg hq0 (sub_nonneg.mpr h1)]

theorem dense_far_joint_interpolation (K D A B w v : ℝ)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hs : 0 < w+v)
    (hA : K+D ≤ A) (hB : K+D ≤ B) :
    K+D ≤ (w*A+v*B)/(w+v) := by
  apply (le_div_iff₀ hs).2
  nlinarith [mul_nonneg hw (sub_nonneg.mpr hA), mul_nonneg hv (sub_nonneg.mpr hB)]

theorem dense_far_central_separation :
    (22/25 : ℝ) < 2239/2500 ∧
    (22/25 : ℝ)+(1/5)^2 = 23/25 ∧
    (22/25 : ℝ)+(1/5)^2 > 2239/2500 := by norm_num

end Erdos552
#print axioms Erdos552.dense_far_disjoint_sum
#print axioms Erdos552.dense_far_binary_zero_debit
#print axioms Erdos552.dense_far_uniform_gap
#print axioms Erdos552.dense_far_fractional_lower
#print axioms Erdos552.dense_far_joint_interpolation
#print axioms Erdos552.dense_far_central_separation
