namespace Fleet661OpposedBox

theorem rotated_box_distance (a b c d : ℤ) :
    (a+d)^2+(b-c)^2 =
      a^2+b^2+c^2+d^2+2*(a*d-b*c) := by ring

theorem odd_odd_norm (a b : ℤ) :
    (2*a+1)^2+(2*b+1)^2 = 2*(2*a^2+2*a+2*b^2+2*b+1) := by ring

theorem multiply_one_add_i_norm (a b : ℤ) :
    (a-b)^2+(a+b)^2 = 2*(a^2+b^2) := by ring

theorem gaussian_division_norm (a b c d x y : ℤ)
    (hx : x=a*c-b*d) (hy : y=a*d+b*c) :
    x^2+y^2=(a^2+b^2)*(c^2+d^2) := by
  rw [hx, hy]
  ring

theorem central_radius_budget (M z e : ℝ)
    (h1 : z ≤ M) (h2 : e ≤ M) :
    z+e ≤ 2*M := by linarith

end Fleet661OpposedBox
