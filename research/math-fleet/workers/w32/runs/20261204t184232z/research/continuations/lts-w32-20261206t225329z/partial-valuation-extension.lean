import FormalConjectures.ErdosProblems.«661»

namespace Fleet661

theorem partial_disagreement_range (e a b : ℕ) (hb : b < e) :
    a ≤ a+b ∧ a+b < a+e := by omega

theorem partial_ambiguity_bound (e a w j : ℕ)
    (ha : a < e) (hd : a ≤ w ∧ w < a+e)
    (hs : e+2*a ≤ w ∨ (j < a ∧ w = e+2*j)) :
    0 < a ∧ e ≤ w ∧ w < e+a := by omega

theorem partial_unit_pin_unambiguous (e b w : ℕ) (hb : b < e)
    (hd : w = b) (hs : e ≤ w) : False := by omega

theorem partial_parity_recovery (x y z z' : ℕ)
    (hz : z ≤ 1) (hz' : z' ≤ 1)
    (h : (x+y+z)%2 = 0) (h' : (x+y+z')%2 = 0) : z = z' := by omega

theorem partial_quadratic_fiber (P c d x y : ℤ)
    (h : P*x*x+c*x+d = P*y*y+c*y+d) :
    (x-y)*(P*(x+y)+c) = 0 := by
  linear_combination h

theorem partial_quadratic_no_three (P c d x y z : ℤ)
    (hP : P ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z)
    (h₁ : P*x*x+c*x+d = P*y*y+c*y+d)
    (h₂ : P*x*x+c*x+d = P*z*z+c*z+d) : y = z := by
  have h₃ := partial_quadratic_fiber P c d x y h₁
  have h₄ := partial_quadratic_fiber P c d x z h₂
  have hy := (mul_eq_zero.mp h₃).resolve_left (sub_ne_zero.mpr hxy)
  have hz := (mul_eq_zero.mp h₄).resolve_left (sub_ne_zero.mpr hxz)
  have h₅ : P*(y-z) = 0 := by linear_combination hy - hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₅).resolve_left hP)

theorem partial_cross_tag_collision_formula (P a b c d : ℤ)
    (h : P*(b*b-c*c) = 2*a*(P*b-d*c)) :
    P*(a-b)*(a-b) = P*a*a+P*c*c-2*a*d*c := by
  linear_combination h

theorem partial_cross_tag_collision_example :
    (61295-(-943 : ℤ))^2+(-37440-576)^2 = 5318784900 ∧
    (61295-(-3055 : ℤ))^2+(-37440-(-71760))^2 = 5318784900 := by
  norm_num

end Fleet661
