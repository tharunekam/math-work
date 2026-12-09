import Mathlib

namespace Fleet661

/-- Research only: first and second moments of the four quarter-turn labels. -/
theorem grouped_orbit_label_moments (a b x y : ℝ) (h : x^2 + y^2 = a*b) :
    (a+b+2*x)+(a+b-2*x)+(a+b+2*y)+(a+b-2*y) = 4*(a+b) ∧
    (a+b+2*x)^2+(a+b-2*x)^2+(a+b+2*y)^2+(a+b-2*y)^2 =
      4*(a+b)^2+8*a*b := by
  constructor
  · ring
  · calc
      _ = 4*(a+b)^2+8*(x^2+y^2) := by ring
      _ = _ := by rw [h]

/-- Research only: exact missing-label sum for a three-label overlap. -/
theorem grouped_orbit_three_shared_missing_sum (a b c u v s t : ℝ)
    (hbc : b ≠ c)
    (hsb : s+u = 4*(a+b)) (hsc : s+v = 4*(a+c))
    (htb : t+u^2 = 4*(a+b)^2+8*a*b)
    (htc : t+v^2 = 4*(a+c)^2+8*a*c) :
    u+v = 4*a+b+c := by
  have hd : u-v = 4*(b-c) := by linarith
  have hp : (u-v)*(u+v) = 4*(b-c)*(4*a+b+c) := by
    nlinarith [htb, htc]
  rw [hd] at hp
  have hz : (4*(b-c))*(u+v-(4*a+b+c)) = 0 := by
    rw [mul_sub, hp, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hbc)))

/-- Research only: equal radius and projection give a signed perpendicular projection. -/
theorem grouped_orbit_equal_projection (a b x y u v : ℝ)
    (hn : x^2+y^2 = u^2+v^2) (hd : a*x+b*y = a*u+b*v) :
    a*y-b*x = a*v-b*u ∨ a*y-b*x = -(a*v-b*u) := by
  have he : (a*y-b*x)^2 = (a*v-b*u)^2 := by
    calc
      _ = (a^2+b^2)*(x^2+y^2)-(a*x+b*y)^2 := by ring
      _ = (a^2+b^2)*(u^2+v^2)-(a*u+b*v)^2 := by rw [hn, hd]
      _ = _ := by ring
  have hz : ((a*y-b*x)-(a*v-b*u))*((a*y-b*x)+(a*v-b*u)) = 0 := by
    calc
      _ = (a*y-b*x)^2-(a*v-b*u)^2 := by ring
      _ = 0 := by rw [he, sub_self]
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    linarith

/-- Research only: coincident adjacent and opposite chord vectors force a radial ratio. -/
theorem grouped_orbit_adjacent_opposite_ratio (x y u v : ℝ)
    (h1 : 2*x = u-v) (h2 : 2*y = u+v) :
    u^2+v^2 = 2*(x^2+y^2) := by
  calc
    _ = ((u-v)^2+(u+v)^2)/2 := by ring
    _ = _ := by rw [← h1, ← h2]; ring

end Fleet661
