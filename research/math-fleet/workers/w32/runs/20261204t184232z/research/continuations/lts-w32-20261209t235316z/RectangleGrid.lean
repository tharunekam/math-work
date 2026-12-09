import Mathlib.Tactic

namespace Fleet661

/-- Every scalar rectangle equality is forced by a separated row and column sum. -/
theorem rectangleGrid_separable {I J : Type*} (a : I → J → ℤ)
    (i0 : I) (j0 : J)
    (h : ∀ i u j v, a i j + a u v = a i v + a u j) (i : I) (j : J) :
    a i j = a i j0 + a i0 j - a i0 j0 := by
  linarith [h i i0 j j0]

/-- The two rectangle matchings give identical attained squared labels. -/
theorem rectangleGrid_equal_labels (x y u v s t a b : ℤ) :
    ((x+s)+(u+a))^2 + ((y+t)+(v+b))^2 =
    ((x+a)+(u+s))^2 + ((y+b)+(v+t))^2 := by
  ring

/-- A four-corner parallelogram inside a disk must pay for both side lengths. -/
theorem rectangleGrid_radius (x y u v s t X : ℤ)
    (h0 : x^2+y^2 ≤ X)
    (h1 : (x+u)^2+(y+v)^2 ≤ X)
    (h2 : (x+s)^2+(y+t)^2 ≤ X)
    (h3 : (x+u+s)^2+(y+v+t)^2 ≤ X) :
    u^2+v^2+s^2+t^2 ≤ 4*X := by
  have h : x^2+y^2+((x+u)^2+(y+v)^2)+((x+s)^2+(y+t)^2)+
      ((x+u+s)^2+(y+v+t)^2) =
      (2*x+u+s)^2+(2*y+v+t)^2+u^2+v^2+s^2+t^2 := by ring
  nlinarith [sq_nonneg (2*x+u+s), sq_nonneg (2*y+v+t)]

/-- Combining exact Gaussian norm-factor witnesses with the radius inequality. -/
theorem rectangleGrid_factor_budget (q1 q2 a b X : ℤ)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : q1*a+q2*b ≤ 4*X) : q1+q2 ≤ 4*X := by
  nlinarith [mul_nonneg hq1 (sub_nonneg.mpr ha), mul_nonneg hq2 (sub_nonneg.mpr hb)]

end Fleet661
