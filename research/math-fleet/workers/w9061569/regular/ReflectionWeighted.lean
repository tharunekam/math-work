import Mathlib

namespace Erdos552

theorem reflection_weighted_integer_cases (l : ℤ) (h : 0 ≤ l) :
    l = 0 ∨ l = 1 ∨ l = 2 ∨ 3 ≤ l := by omega

theorem reflection_weighted_even_alt (l : ℝ)
    (h : l = 1 ∨ l = 2 ∨ 3 ≤ l) :
    12*l-16 ≤ (2/3)*l*(l^2+2) := by
  rcases h with h|h|h
  · rw [h]; norm_num
  · rw [h]; norm_num
  · have h0 : 0 ≤ l-3 := by linarith
    have hq : 0 ≤ l^2+2*l-12 := by
      rw [show l^2+2*l-12 = (l-3)^2+8*(l-3)+3 by ring]
      positivity
    have hp := mul_nonneg (show 0 ≤ l-2 by linarith) hq
    nlinarith only [hp]

theorem reflection_weighted_odd (l E : ℝ) (hl : 0 ≤ l)
    (h : l = 0 ∨ l = 1 ∨ l = 2 ∨ 3 ≤ l)
    (hE : l*(l+1) ≤ (2*l+1)*(E -
      ((2/3)*l*(l^2-1)+(2/3)*(l+1)*((l+1)^2-1))/2)) :
    6*(2*l+1)-94/5 ≤ E := by
  have hp : 0 ≤ (l-2)*(5*l^3+20*l^2-40*l-24) := by
    rcases h with h|h|h|h
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h]; norm_num
    · have h0 : 0 ≤ l-3 := by linarith
      have hq : 0 ≤ 5*l^3+20*l^2-40*l-24 := by
        rw [show 5*l^3+20*l^2-40*l-24 =
          5*(l-3)^3+65*(l-3)^2+215*(l-3)+171 by ring]
        positivity
      exact mul_nonneg (show 0 ≤ l-2 by linarith) hq
  have he : 0 ≤ (2*l+1)*(E-(6*(2*l+1)-94/5)) := by
    nlinarith only [hE,hp]
  by_contra! hn
  have hn' := mul_neg_of_pos_of_neg
    (show 0 < 2*l+1 by linarith)
    (show E-(6*(2*l+1)-94/5) < 0 by linarith)
  linarith only [he,hn']

theorem reflection_weighted_budget {ι : Type*} (S : Finset ι)
    (k s t e : ι → ℝ)
    (h : ∀ i ∈ S, 6*k i-(44/5)*s i-10*t i ≤ e i) :
    6*(∑ i ∈ S, k i)-(44/5)*(∑ i ∈ S, s i)-10*(∑ i ∈ S, t i)
      ≤ ∑ i ∈ S, e i := by
  classical
  have h' := Finset.sum_le_sum (fun i hi => h i hi)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h'
  exact h'

theorem reflection_weighted_coefficient (s t e : ℝ)
    (he : e ≤ 3/2) (h : 6-(44/5)*s-10*t ≤ e) :
    45/188 ≤ s ∨ 45/188 ≤ t := by
  by_contra hn
  push_neg at hn
  linarith [hn.1,hn.2]

end Erdos552

#print axioms Erdos552.reflection_weighted_integer_cases
#print axioms Erdos552.reflection_weighted_even_alt
#print axioms Erdos552.reflection_weighted_odd
#print axioms Erdos552.reflection_weighted_budget
#print axioms Erdos552.reflection_weighted_coefficient
