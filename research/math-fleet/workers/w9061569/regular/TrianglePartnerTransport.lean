import Mathlib

namespace Erdos552

theorem partner_weighted_pair (a b x : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x*(a+b-1) ≤ a*b := by
  by_cases h : a+b-1 ≤ 0
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hx h) (mul_nonneg ha hb)
  · have h1 := mul_nonneg (sub_nonneg.mpr hx') (le_of_not_ge h)
    have h2 := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')
    nlinarith only [h1,h2]

theorem partner_weighted_triangle (a b c x y z : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    x*(b+c-1)+y*(a+c-1)+z*(a+b-1) ≤ a*b+b*c+c*a := by
  have h1 := partner_weighted_pair b c x hb hb' hc hc' hx hx'
  have h2 := partner_weighted_pair a c y ha ha' hc hc' hy hy'
  have h3 := partner_weighted_pair a b z ha ha' hb hb' hz hz'
  nlinarith only [h1,h2,h3]

theorem partner_weighted_triangle_sum {ι : Type*} (s : Finset ι)
    (a b c x y z : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1)
    (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 1)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ 1)
    (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i ≤ 1) :
    (∑ i ∈ s, (x i*(b i+c i-1)+y i*(a i+c i-1)+z i*(a i+b i-1))) ≤
      ∑ i ∈ s, (a i*b i+b i*c i+c i*a i) := by
  exact Finset.sum_le_sum (fun i hi => partner_weighted_triangle
    (a i) (b i) (c i) (x i) (y i) (z i)
    (ha i hi).1 (ha i hi).2 (hb i hi).1 (hb i hi).2 (hc i hi).1 (hc i hi).2
    (hx i hi).1 (hx i hi).2 (hy i hi).1 (hy i hi).2 (hz i hi).1 (hz i hi).2)

theorem partner_projection_cross (l u h z : ℝ)
    (hl : l ≤ h) (hu : h ≤ u) :
    0 ≤ (min u (max l z)-z)*(h-min u (max l z)) := by
  by_cases hz : z ≤ l
  · rw [max_eq_left hz, min_eq_right (le_trans hl hu)]
    exact mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hl)
  · have hz' : l ≤ z := le_of_not_ge hz
    rw [max_eq_right hz']
    by_cases hz2 : u ≤ z
    · rw [min_eq_left hz2]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hz2) (sub_nonpos.mpr hu)
    · rw [min_eq_right (le_of_not_ge hz2)]
      simp

theorem partner_projection_debit_sum {ι : Type*} (s : Finset ι)
    (h h0 w : ι → ℝ) (δ gap : ℝ) (hd : 0 ≤ δ)
    (hp : 0 ≤ ∑ i ∈ s, 2*h0 i*(h i-h0 i))
    (hg : gap ≤ ∑ i ∈ s, w i*(h i-h0 i)) :
    (∑ i ∈ s, (h0 i)^2) + 2*δ*gap - δ^2*(∑ i ∈ s, (w i)^2) ≤
      ∑ i ∈ s, (h i)^2 := by
  have hs := Finset.sum_le_sum (s := s) (fun i _ =>
    show (h0 i)^2 + 2*h0 i*(h i-h0 i) + 2*δ*(w i*(h i-h0 i)) - δ^2*(w i)^2 ≤ (h i)^2 by
      nlinarith only [sq_nonneg (h i-h0 i-δ*w i)])
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hm := mul_nonneg hd (sub_nonneg.mpr hg)
  nlinarith only [hs,hp,hm]

theorem partner_projection_optimal_debit (gap norm : ℝ) (hn : 0 < norm) :
    2*(gap/norm)*gap-(gap/norm)^2*norm=gap^2/norm := by
  field_simp
  <;> ring

theorem partner_quotient_rounding (x y z : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    7*x+7*y+4*z-6 ≤ 2*x^2+2*y^2+10*x*y+4*z^2 := by
  by_cases h : x+y ≤ 1
  · have h1 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 5-2*(x+y) by linarith)
    have h2 := mul_nonneg hx hy
    nlinarith only [h1,h2,sq_nonneg (2*z-1)]
  · have h1 := mul_nonneg (show 0 ≤ x+y-1 by linarith) (show 0 ≤ 2*(x+y)+1 by linarith)
    have h2 := mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')
    nlinarith only [h1,h2,sq_nonneg (2*z-1)]

theorem partner_quotient_jensen (x y z : ℝ) :
    (7*x+7*y+4*z)^2 ≤
    12*(2*x^2+2*y^2+10*x*y+4*z^2)+6*(7*x^2+7*y^2+4*z^2) := by
  nlinarith only [sq_nonneg (x-y),sq_nonneg (x+y-2*z)]

theorem partner_quotient_separation :
    (2:ℝ)*5 > 7+2 ∧
    (2:ℝ)/90 ≤ 1/9 ∧ (5:ℝ)/90 ≤ 1/9 ∧ (4:ℝ)/90 ≤ 1/9 := by
  norm_num

end Erdos552

#print axioms Erdos552.partner_weighted_pair
#print axioms Erdos552.partner_weighted_triangle
#print axioms Erdos552.partner_weighted_triangle_sum
#print axioms Erdos552.partner_projection_cross
#print axioms Erdos552.partner_projection_debit_sum
#print axioms Erdos552.partner_projection_optimal_debit
#print axioms Erdos552.partner_quotient_rounding
#print axioms Erdos552.partner_quotient_jensen
#print axioms Erdos552.partner_quotient_separation
