import Mathlib

namespace Erdos552

theorem triangle_moment_rounding (a b c : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    0 ≤ 2*(a*b+b*c+c*a) ∧
    2*(a+b+c)-2 ≤ 2*(a*b+b*c+c*a) ∧
    4*(a+b+c)-6 ≤ 2*(a*b+b*c+c*a) := by
  have hab := mul_nonneg ha hb
  have hbc := mul_nonneg hb hc
  have hca := mul_nonneg hc ha
  have hcube := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')) (sub_nonneg.mpr hc')
  have habc := mul_nonneg hab hc
  have h₁ := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')
  have h₂ := mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hc')
  have h₃ := mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr ha')
  exact ⟨by linarith, by nlinarith only [hcube, habc], by nlinarith only [h₁,h₂,h₃]⟩

theorem triangle_moment_rounding_sum {ι : Type*} (s : Finset ι)
    (a b c : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1)
    (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 1) :
    (∑ i ∈ s, (2*(a i+b i+c i)-2)) ≤ ∑ i ∈ s, 2*(a i*b i+b i*c i+c i*a i) := by
  exact Finset.sum_le_sum (fun i hi => (triangle_moment_rounding
    (a i) (b i) (c i) (ha i hi).1 (ha i hi).2
    (hb i hi).1 (hb i hi).2 (hc i hi).1 (hc i hi).2).2.1)

theorem triangle_moment_square (a b c : ℝ) :
    2*(a*b+b*c+c*a)=(a+b+c)^2-(a^2+b^2+c^2) := by ring

private theorem moment_distance (l u h z : ℝ) (hl : l ≤ h) (hu : h ≤ u) :
    (max 0 (l-z))^2 + (max 0 (z-u))^2 ≤ (h-z)^2 := by
  by_cases h1 : z ≤ l
  · rw [max_eq_right (sub_nonneg.mpr h1),
      max_eq_left (sub_nonpos.mpr (le_trans h1 (le_trans hl hu)))]
    have hh : 0 ≤ (h-l)*(h+l-2*z) := mul_nonneg (sub_nonneg.mpr hl) (by linarith)
    nlinarith
  · have h1' : l ≤ z := le_of_not_ge h1
    rw [max_eq_left (sub_nonpos.mpr h1')]
    by_cases h2 : u ≤ z
    · rw [max_eq_right (sub_nonneg.mpr h2)]
      have hh : 0 ≤ (u-h)*(2*z-u-h) := mul_nonneg (sub_nonneg.mpr hu) (by linarith)
      nlinarith
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h2))]
      nlinarith [sq_nonneg (h-z)]

theorem triangle_moment_dual_pointwise (x y l u z : ℝ)
    (hl : l ≤ x+y) (hu : x+y ≤ u) :
    2*z*(x+y)-z^2+(max 0 (l-z))^2+(max 0 (z-u))^2-(x-y)^2 ≤ 4*x*y := by
  have hh := moment_distance l u (x+y) z hl hu
  nlinarith only [hh]

theorem triangle_moment_dual_sum {ι : Type*} (s : Finset ι)
    (x y l u q : ι → ℝ) (z γ R : ℝ) (hg : 0 ≤ γ)
    (hl : ∀ i ∈ s, l i ≤ x i+y i) (hu : ∀ i ∈ s, x i+y i ≤ u i)
    (hm : R ≤ ∑ i ∈ s, q i*(x i+y i)) :
    2*z*(∑ i ∈ s, (x i+y i)) + 2*γ*R +
      (∑ i ∈ s, (-(z+γ*q i)^2 + (max 0 (l i-(z+γ*q i)))^2
        + (max 0 ((z+γ*q i)-u i))^2 - (x i-y i)^2)) ≤ ∑ i ∈ s, 4*x i*y i := by
  have hsum := Finset.sum_le_sum (fun i hi => triangle_moment_dual_pointwise
    (x i) (y i) (l i) (u i) (z+γ*q i) (hl i hi) (hu i hi))
  have heq :
      (∑ i ∈ s, (2*(z+γ*q i)*(x i+y i)-(z+γ*q i)^2
        +(max 0 (l i-(z+γ*q i)))^2+(max 0 ((z+γ*q i)-u i))^2-(x i-y i)^2)) =
      2*z*(∑ i ∈ s, (x i+y i)) + 2*γ*(∑ i ∈ s, q i*(x i+y i)) +
      (∑ i ∈ s, (-(z+γ*q i)^2 + (max 0 (l i-(z+γ*q i)))^2
        + (max 0 ((z+γ*q i)-u i))^2 - (x i-y i)^2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [heq] at hsum
  have hp := mul_nonneg hg (sub_nonneg.mpr hm)
  nlinarith only [hsum,hp]

theorem triangle_moment_separation :
    (3/4 : ℝ)*(6/7)^2+(1/8)*(3/8)^2+(1/8)*(6/7)^2 + 1/336 =
      (3/4)*(5/6)^2+(1/8)*(3/8)^2+(1/8) ∧
    (1783/1792 : ℝ)-1/672=763/768 ∧
    (763/768 : ℝ) < 497/500 ∧ (497/500 : ℝ) < 1783/1792 := by
  norm_num

end Erdos552

#print axioms Erdos552.triangle_moment_rounding
#print axioms Erdos552.triangle_moment_rounding_sum
#print axioms Erdos552.triangle_moment_square
#print axioms Erdos552.triangle_moment_dual_pointwise
#print axioms Erdos552.triangle_moment_dual_sum
#print axioms Erdos552.triangle_moment_separation
