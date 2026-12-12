import Mathlib

open scoped BigOperators

namespace Erdos552

theorem cubic_shifted_nonexceptional (a u x : ℝ) (hx : x ≤ a) :
    x^3+(2*u-a)*x^2+(u^2-2*a*u)*x ≤ a*u^2 := by
  have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sq_nonneg (x+u))
  nlinarith only [h]

theorem cubic_shifted_exceptional (a S u x : ℝ)
    (ha : 0 ≤ a) (has : a ≤ S) (hu : 0 ≤ u) (hxs : x ≤ S) :
    x^3+(2*u-a)*x^2+(u^2-2*a*u)*x ≤ a*u^2+(S-a)*(S+u)^2 := by
  by_cases hx : x ≤ a
  · have h := cubic_shifted_nonexceptional a u x hx
    have hc := mul_nonneg (sub_nonneg.mpr has) (sq_nonneg (S+u))
    linarith only [h,hc]
  · have hs : (x+u)^2 ≤ (S+u)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxs)
        (by linarith : 0 ≤ S+x+2*u)]
    have h : (x-a)*(x+u)^2 ≤ (S-a)*(S+u)^2 := by
      calc
        _ ≤ (S-a)*(x+u)^2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (x+u))
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr has)
    nlinarith only [h]

theorem cubic_shifted_finite_budget {ι : Type*}
    (F : Finset ι) (f : ι → ℝ) (a S u top : ℝ)
    (ha : 0 ≤ a) (has : a ≤ S) (hu : 0 ≤ u) (ht : top ≤ S)
    (h : ∀ i ∈ F, f i ≤ a) :
    ((∑ i ∈ F, (f i)^3)+top^3) +
      (2*u-a)*((∑ i ∈ F, (f i)^2)+top^2) +
      (u^2-2*a*u)*((∑ i ∈ F, f i)+top)
      ≤ a*u^2*((F.card:ℝ)+1)+(S-a)*(S+u)^2 := by
  have hs : (∑ i ∈ F, ((f i)^3+(2*u-a)*(f i)^2+(u^2-2*a*u)*(f i)))
      ≤ ∑ _i ∈ F, a*u^2 :=
    Finset.sum_le_sum fun i hi => cubic_shifted_nonexceptional a u (f i) (h i hi)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have ht' := cubic_shifted_exceptional a S u top ha has hu ht
  nlinarith only [hs,ht']

theorem cubic_shifted_positive_mass (b t v : ℝ) (ht : 0 ≤ t)
    (hb : t < b) (hv : 0 ≤ v)
    (h : (max 0 (b-t-v))^2 ≤ v*(t+v)) :
    (b-t)^2 ≤ (2*b-t)*v := by
  by_cases hz : 0 ≤ b-t-v
  · rw [max_eq_right hz] at h
    nlinarith only [h]
  · have h1 : b-t ≤ v := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ b-t)
    have h3 := mul_le_mul_of_nonneg_right (by linarith : b-t ≤ 2*b-t) hv
    nlinarith only [h2,h3]

end Erdos552

#print axioms Erdos552.cubic_shifted_nonexceptional
#print axioms Erdos552.cubic_shifted_exceptional
#print axioms Erdos552.cubic_shifted_finite_budget
#print axioms Erdos552.cubic_shifted_positive_mass
