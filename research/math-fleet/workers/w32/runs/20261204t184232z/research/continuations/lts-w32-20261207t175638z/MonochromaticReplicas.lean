import Mathlib

namespace Fleet661

-- Elementary interfaces for the monochromatic replica argument.
theorem replica_norm_expansion (a b x y t : ℝ) :
    (a*x-b*y)^2 + (b*x+a*y+t)^2 =
      (a^2+b^2)*(x^2+y^2)+2*t*(b*x+a*y)+t^2 := by
  ring

theorem replica_second_difference (x y : ℤ) :
    (x^2+(y-1)^2)+(x^2+(y+1)^2)-2*(x^2+y^2) = 2 := by
  ring

theorem replica_odd_difference (x y : ℤ) :
    (x^2+(y+1)^2)-(x^2+y^2) = 2*y+1 := by
  ring

theorem replica_rank_one_identity (a b t : ℝ) :
    (a^2+b^2)*t^2 = (t*a)^2+(t*b)^2 := by
  ring

theorem replica_difference_det (a b c d t u : ℝ) :
    (a^2+b^2-c^2-d^2)*(t^2-u^2) -
      ((t*a-u*c)^2+(t*b-u*d)^2) =
      -((u*a-t*c)^2+(u*b-t*d)^2) := by
  ring

theorem replica_convex_det (a b c d t u s : ℝ) :
    ((1-s)*(a^2+b^2)+s*(c^2+d^2))*((1-s)*t^2+s*u^2) -
      (((1-s)*t*a+s*u*c)^2+((1-s)*t*b+s*u*d)^2) =
      s*(1-s)*((u*a-t*c)^2+(u*b-t*d)^2) := by
  ring

theorem replica_same_sign_label (a b c d t u : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hs : t^2 = u^2)
    (ha : t*a = u*c) (hb : t*b = u*d) :
    t = u ∧ a = c ∧ b = d := by
  have hfac : (t-u)*(t+u) = 0 := by nlinarith [hs]
  have h : t = u := by
    rcases mul_eq_zero.mp hfac with h | h <;> linarith
  subst u
  exact ⟨rfl, mul_left_cancel₀ (ne_of_gt ht) ha, mul_left_cancel₀ (ne_of_gt ht) hb⟩

end Fleet661
