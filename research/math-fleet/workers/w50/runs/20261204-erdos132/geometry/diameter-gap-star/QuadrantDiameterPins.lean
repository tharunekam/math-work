import Mathlib.Tactic

namespace Erdos132.QuadrantPins

/-- A noncentral mate farthest from an angularly interior pin in the first
quadrant has both signed components nonpositive. All pins are measured using
ordinary squared real-plane coordinates relative to the center of the circle. -/
theorem farthest_direction {x₀ y₀ x₁ y₁ x₂ y₂ a b R : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₀ : 0 ≤ y₀)
    (h₀₁ : y₀ < y₁) (h₁₂ : y₁ < y₂)
    (r₀ : x₀^2+y₀^2=R) (r₁ : x₁^2+y₁^2=R) (r₂ : x₂^2+y₂^2=R)
    (left : (x₀-a)^2+(y₀-b)^2 ≤ (x₁-a)^2+(y₁-b)^2)
    (right : (x₂-a)^2+(y₂-b)^2 ≤ (x₁-a)^2+(y₁-b)^2) : a ≤ 0 ∧ b ≤ 0 := by
  have hy₁ : 0 < y₁ := lt_of_le_of_lt hy₀ h₀₁
  have hy₂ : 0 < y₂ := hy₁.trans h₁₂
  have x₁₀ : x₁ < x₀ := by
    by_contra! wrong
    have xp := mul_nonneg (sub_nonneg.mpr wrong) (add_nonneg hx₁ hx₀)
    have yp := mul_pos (sub_pos.mpr h₀₁) (add_pos_of_pos_of_nonneg hy₁ hy₀)
    nlinarith only [r₀,r₁,xp,yp]
  have x₂₁ : x₂ < x₁ := by
    by_contra! wrong
    have xp := mul_nonneg (sub_nonneg.mpr wrong) (add_nonneg hx₂ hx₁)
    have yp := mul_pos (sub_pos.mpr h₁₂) (add_pos hy₂ hy₁)
    nlinarith only [r₁,r₂,xp,yp]
  have x₁pos : 0 < x₁ := lt_of_le_of_lt hx₂ x₂₁
  have x₀pos : 0 < x₀ := x₁pos.trans x₁₀
  have dy₀ := sub_pos.mpr h₀₁
  have dy₁ := sub_pos.mpr h₁₂
  have dx₀ := add_pos x₀pos x₁pos
  have dx₁ := add_pos_of_pos_of_nonneg x₁pos hx₂
  have slope₀ : (x₀-x₁)/(y₁-y₀)=(y₁+y₀)/(x₀+x₁) := by
    apply (div_eq_div_iff dy₀.ne' dx₀.ne').2
    nlinarith only [r₀,r₁]
  have slope₁ : (x₁-x₂)/(y₂-y₁)=(y₂+y₁)/(x₁+x₂) := by
    apply (div_eq_div_iff dy₁.ne' dx₁.ne').2
    nlinarith only [r₁,r₂]
  have slopes : (x₀-x₁)/(y₁-y₀)<(x₁-x₂)/(y₂-y₁) := by
    rw [slope₀,slope₁]
    apply (div_lt_div_iff₀ dx₀ dx₁).2
    have first := mul_pos (sub_pos.mpr (h₀₁.trans h₁₂)) dx₀
    have second := mul_nonneg (add_nonneg hy₁.le hy₀) (sub_nonneg.mpr (x₂₁.trans x₁₀).le)
    nlinarith only [first,second]
  have lower : b ≤ a*((x₀-x₁)/(y₁-y₀)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ dy₀).2
    nlinarith only [r₀,r₁,left]
  have upper : a*((x₁-x₂)/(y₂-y₁)) ≤ b := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ dy₁).2
    nlinarith only [r₁,r₂,right]
  have first : a ≤ 0 := by
    by_contra! positive
    exact (not_lt_of_ge (upper.trans lower)) (mul_lt_mul_of_pos_left slopes positive)
  exact ⟨first,lower.trans (mul_nonpos_of_nonpos_of_nonneg first
    (div_nonneg (sub_nonneg.mpr x₁₀.le) dy₀.le))⟩

/-- Every other pin in that quadrant is farther than the circle radius from
the mate, so its distance belongs to a strictly greater rank. -/
theorem all_farther {x y a b R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (radius : x^2+y^2=R) (ha : a ≤ 0) (hb : b ≤ 0) (different : 0<a^2+b^2) :
    R < (x-a)^2+(y-b)^2 := by
  nlinarith only [radius,different,mul_nonpos_of_nonneg_of_nonpos hx ha,
    mul_nonpos_of_nonneg_of_nonpos hy hb]

end Erdos132.QuadrantPins

#print axioms Erdos132.QuadrantPins.farthest_direction
#print axioms Erdos132.QuadrantPins.all_farther
