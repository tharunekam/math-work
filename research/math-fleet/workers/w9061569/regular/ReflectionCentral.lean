import Mathlib

namespace Erdos552

theorem reflection_central_even (l m : ℝ) (hl : 0 ≤ l) (hm : 1 ≤ m)
    (h₁ : 0 ≤ (l-m)*(l-m-1)) (h₂ : 0 ≤ (l-m+1)*(l-m)) :
    2*l*m^2-(4*m^3+2*m)/3+2*m*|l-m| ≤ (2/3)*l*(l^2-1) := by
  by_cases h : l ≤ m
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hp := mul_nonneg h₂ (show 0 ≤ l+2*m-1 by linarith)
    nlinarith only [hp]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))]
    have hp := mul_nonneg h₁ (show 0 ≤ l+2*m+1 by linarith)
    nlinarith only [hp]

theorem reflection_central_alt (l m f : ℝ) (hm : 1 ≤ m)
    (h₀ : 2*l*m^2-(4*m^3+2*m)/3+2*m*|l-m| ≤ f) :
    2*l*m^2-(4*m^3+2*m)/3+2*m ≤ f+2*l := by
  by_cases h : l ≤ m
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h₀
    have hp := mul_nonneg (show 0 ≤ m-1 by linarith) (show 0 ≤ m-l by linarith)
    nlinarith only [hp,h₀]
  · have ha : 0 ≤ 2*m*|l-m| := by positivity
    linarith only [h₀,ha,lt_of_not_ge h]

theorem reflection_central_odd (l m f g e : ℝ) (hm : 0 ≤ m)
    (h₀ : 2*l*m^2-(4*m^3+2*m)/3+2*m*|l-m| ≤ f)
    (h₁ : 2*(l+1)*m^2-(4*m^3+2*m)/3+2*m*|l+1-m| ≤ g)
    (hE : (f+g)/2 ≤ e) :
    (2*l+1)*m^2-(4*m^3+2*m)/3+m ≤ e := by
  have hab : 1 ≤ |l-m|+|l+1-m| := by
    linarith only [neg_le_abs (l-m), le_abs_self (l+1-m)]
  have hp := mul_le_mul_of_nonneg_left hab hm
  nlinarith only [h₀,h₁,hE,hp]

theorem reflection_central_budget {ι : Type*} (S : Finset ι)
    (k s t e : ι → ℝ) (m : ℝ)
    (h : ∀ i ∈ S, m^2*k i-((4*m^3+2*m)/6-m)*s i-((4*m^3+2*m)/6)*t i ≤ e i) :
    m^2*(∑ i ∈ S, k i)-((4*m^3+2*m)/6-m)*(∑ i ∈ S, s i)
       -((4*m^3+2*m)/6)*(∑ i ∈ S, t i) ≤ ∑ i ∈ S, e i := by
  classical
  have h' := Finset.sum_le_sum (fun i hi => h i hi)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h'
  exact h'

theorem reflection_central_quarter (s t e : ℝ)
    (he : e ≤ 3/2) (h : 4-4*s-6*t ≤ e) :
    1/4 ≤ s ∨ 1/4 ≤ t := by
  by_contra hn
  push_neg at hn
  linarith [hn.1,hn.2]

end Erdos552

#print axioms Erdos552.reflection_central_even
#print axioms Erdos552.reflection_central_alt
#print axioms Erdos552.reflection_central_odd
#print axioms Erdos552.reflection_central_budget
#print axioms Erdos552.reflection_central_quarter
