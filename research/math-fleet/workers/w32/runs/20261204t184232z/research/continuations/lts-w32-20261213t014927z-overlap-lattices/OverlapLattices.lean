import Mathlib.Tactic

namespace Fleet661OverlapLattices

theorem norm_product (a b c d : ℤ) :
    (a*c-b*d)^2 + (a*d+b*c)^2 = (a^2+b^2)*(c^2+d^2) := by
  ring

theorem equal_label_radial (D s t t' c c' : ℤ)
    (h : D*(s+t)-c = D*(s+t')-c') :
    D*(t-t') = c-c' := by
  linear_combination h

theorem equal_distance_even (a b x y z w : ℤ)
    (h : (x-a)^2 + (y-b)^2 = (z-a)^2 + (w-b)^2) :
    (2 : ℤ) ∣ (x-z)^2+(y-w)^2 := by
  refine ⟨(x-z)*(x-a)+(y-w)*(y-b), ?_⟩
  linear_combination -h

theorem secant_radius (r2 x y z w : ℝ)
    (h1 : x^2+y^2 ≤ r2) (h2 : z^2+w^2 ≤ r2) :
    (x-z)^2+(y-w)^2 ≤ 4*r2 := by
  nlinarith [sq_nonneg (x+z), sq_nonneg (y+w)]

theorem parity_sharp_exclusion (D r2 N k : ℝ)
    (hk : 1 ≤ k) (hd : 0 < D) (hN : N = 2*D*k)
    (hR : N ≤ 4*r2) (hlarge : 2*r2 < D) : False := by
  nlinarith [mul_nonneg (le_of_lt hd) (sub_nonneg.mpr hk)]

end Fleet661OverlapLattices
