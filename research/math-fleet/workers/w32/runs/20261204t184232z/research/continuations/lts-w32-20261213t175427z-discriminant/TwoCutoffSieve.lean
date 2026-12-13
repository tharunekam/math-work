import Mathlib

namespace W32TwoCutoff

open scoped BigOperators

theorem product_lower (l1 l2 f1 f2 u1 u2 : ℝ)
    (hl1 : l1 ≤ f1) (hl2 : l2 ≤ f2)
    (hf1 : f1 ≤ u1) (hf2 : f2 ≤ u2)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) :
    l1*u2+u1*l2-u1*u2 ≤ f1*f2 := by
  have h1 := mul_nonneg (sub_nonneg.mpr hl1) hu2
  have h2 := mul_nonneg hu1 (sub_nonneg.mpr hl2)
  have h3 := mul_nonneg (sub_nonneg.mpr hf1) (sub_nonneg.mpr hf2)
  nlinarith only [h1,h2,h3]

theorem product_upper (f1 f2 u1 u2 : ℝ)
    (h1 : f1 ≤ u1) (h2 : f2 ≤ u2)
    (hf2 : 0 ≤ f2) (hu1 : 0 ≤ u1) :
    f1*f2 ≤ u1*u2 := mul_le_mul h1 h2 hf2 hu1

theorem product_mean_lower (e v1 v2 l1 l2 u1 u2 : ℝ)
    (he : 0 ≤ e) (he4 : 4*e ≤ 1)
    (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2)
    (hvu1 : v1 ≤ u1) (hvu2 : v2 ≤ u2)
    (hlu1 : (1-e)*v1 ≤ l1) (hlu2 : (1-e)*v2 ≤ l2)
    (huv1 : u1 ≤ (1+e)*v1) (huv2 : u2 ≤ (1+e)*v2) :
    (1-4*e)*v1*v2 ≤ l1*u2+u1*l2-u1*u2 := by
  have hu1 : 0 ≤ u1 := hv1.trans hvu1
  have hu2 : 0 ≤ u2 := hv2.trans hvu2
  have hd1 : u1-l1 ≤ 2*e*u1 := by
    nlinarith only [hlu1,huv1,mul_nonneg he (sub_nonneg.mpr hvu1)]
  have hd2 : u2-l2 ≤ 2*e*u2 := by
    nlinarith only [hlu2,huv2,mul_nonneg he (sub_nonneg.mpr hvu2)]
  have h1 := mul_nonneg (sub_nonneg.mpr hd1) hu2
  have h2 := mul_nonneg hu1 (sub_nonneg.mpr hd2)
  have hprod : v1*v2 ≤ u1*u2 := mul_le_mul hvu1 hvu2 hv2 hu1
  have h3 := mul_nonneg (sub_nonneg.mpr he4) (sub_nonneg.mpr hprod)
  nlinarith only [h1,h2,h3]

theorem fourier_difference_bound {ι : Type*} [Fintype ι]
    (f g : ι → ℝ) (χ : ι → ℂ)
    (h : ∀ i, g i ≤ f i) (hc : ∀ i, ‖χ i‖ ≤ 1) :
    ‖∑ i, (f i-g i) • χ i‖ ≤ ∑ i, (f i-g i) := by
  classical
  calc
    _ ≤ ∑ i, ‖(f i-g i) • χ i‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (h i))]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hc i) (sub_nonneg.mpr (h i))

theorem strip_norm (a b x y e f : ℤ) :
    (2*a*x+a*e+b*f)^2+(2*a*y+a*f-b*e)^2 =
    4*a^2*(x^2+y^2)+(a^2+b^2)*(e^2+f^2)+
      4*a*(x*(a*e+b*f)+y*(a*f-b*e)) := by ring

theorem primitive_label_witness (a b : ℤ) :
    (3*a)^2+b^2-(a^2+b^2)=8*a^2 := by ring

theorem offset_nonzero (e f : ℤ) (h : (e+f)%2=1) : e≠0 ∨ f≠0 := by omega

end W32TwoCutoff

#print axioms W32TwoCutoff.product_lower
#print axioms W32TwoCutoff.product_upper
#print axioms W32TwoCutoff.product_mean_lower
#print axioms W32TwoCutoff.fourier_difference_bound
#print axioms W32TwoCutoff.strip_norm
#print axioms W32TwoCutoff.primitive_label_witness
#print axioms W32TwoCutoff.offset_nonzero
