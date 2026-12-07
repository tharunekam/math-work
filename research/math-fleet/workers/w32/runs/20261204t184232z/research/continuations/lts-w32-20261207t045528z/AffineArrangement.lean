import Mathlib

namespace Fleet661

theorem affine_rank_one_sumdiff {x y u v : ℝ}
    (hp : x * y = u * v) (hs : x ^ 2 + y ^ 2 = u ^ 2 + v ^ 2) :
    (x + y) ^ 2 = (u + v) ^ 2 ∧ (x - y) ^ 2 = (u - v) ^ 2 := by
  constructor <;> nlinarith

theorem affine_rank_one_swap_sign {x y u v : ℝ}
    (hp : x * y = u * v) (hs : x ^ 2 + y ^ 2 = u ^ 2 + v ^ 2) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) ∨
      (x = -v ∧ y = -u) ∨ (x = -u ∧ y = -v) := by
  obtain ⟨hplus, hminus⟩ := affine_rank_one_sumdiff hp hs
  have hp0 : (x + y - (u + v)) * (x + y + (u + v)) = 0 := by nlinarith
  have hm0 : (x - y - (u - v)) * (x - y + (u - v)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp0 with h₁ | h₁ <;> rcases mul_eq_zero.mp hm0 with h₂ | h₂
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

theorem affine_pair_equal_form (x y z w : ℤ) :
    (y^2+w^2)*x^2 - 2*(x*y+z*w)*x*y + (x^2+z^2)*y^2 =
    (x*w-y*z)^2 ∧
    (y^2+w^2)*z^2 - 2*(x*y+z*w)*z*w + (x^2+z^2)*w^2 =
    (x*w-y*z)^2 := by
  constructor <;> ring

theorem affine_pair_gram_det (x y z w : ℤ) :
    (y^2+w^2)*(x^2+z^2)-(x*y+z*w)^2=(x*w-y*z)^2 := by
  ring

theorem affine_integer_realization (a b c d x y : ℤ)
    (h : b^2+d^2=a*c) :
    (a*x+b*y)^2+(d*y)^2=a*(a*x^2+2*b*x*y+c*y^2) := by
  calc
    _ = a^2*x^2+2*a*b*x*y+(b^2+d^2)*y^2 := by ring
    _ = _ := by rw [h]; ring

theorem affine_normal_cross_orthogonality (a b c d e f : ℤ) :
    a*(b*f-c*e)+b*(c*d-a*f)+c*(a*e-b*d)=0 ∧
    d*(b*f-c*e)+e*(c*d-a*f)+f*(a*e-b*d)=0 := by
  constructor <;> ring

theorem affine_gram_height_bound {a b c x y H : ℝ}
    (hH : 0 ≤ H) (ha : |a| ≤ 8*H^4) (hb : |b| ≤ 2*H^4)
    (hc : |c| ≤ 8*H^4) (hx : |x| ≤ H) (hy : |y| ≤ H) :
    |a*x^2+2*b*x*y+c*y^2| ≤ 20*H^6 := by
  have hx2 : |x|^2 ≤ H^2 := by nlinarith [abs_nonneg x]
  have hy2 : |y|^2 ≤ H^2 := by nlinarith [abs_nonneg y]
  have hxy : |x|*|y| ≤ H^2 := by
    calc
      |x|*|y| ≤ H*H := mul_le_mul hx hy (abs_nonneg y) hH
      _ = H^2 := by ring
  calc
    |a*x^2+2*b*x*y+c*y^2| ≤ |a*x^2+2*b*x*y|+|c*y^2| := abs_add_le _ _
    _ ≤ |a*x^2|+|2*b*x*y|+|c*y^2| := by
      exact add_le_add_right (abs_add_le _ _) _
    _ = |a|*|x|^2+2*|b|*(|x|*|y|)+|c|*|y|^2 := by
      simp only [abs_mul, abs_pow, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
      ring
    _ ≤ (8*H^4)*H^2+2*(2*H^4)*H^2+(8*H^4)*H^2 := by
      have ha' := mul_le_mul ha hx2 (sq_nonneg _) (by positivity : 0 ≤ 8*H^4)
      have hb' := mul_le_mul hb hxy (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (by positivity : 0 ≤ 2*H^4)
      have hc' := mul_le_mul hc hy2 (sq_nonneg _) (by positivity : 0 ≤ 8*H^4)
      linarith
    _ = 20*H^6 := by ring

end Fleet661
