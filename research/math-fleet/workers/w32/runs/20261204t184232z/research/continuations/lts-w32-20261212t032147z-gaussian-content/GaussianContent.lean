import Mathlib

namespace Fleet661GaussianContent

theorem diagonal_difference_factor (c R x y u v : ℤ) :
    (c + R*x)^2 + (R*y)^2 - ((c + R*u)^2 + (R*v)^2) =
      R * (2*c*(x-u) + R*(x^2+y^2-u^2-v^2)) := by
  ring

theorem common_scalar_norm (D x y : ℤ) :
    (D*x)^2 + (D*y)^2 = D^2*(x^2+y^2) := by
  ring

theorem fixed_horizontal_vertical_square (x y v : ℤ)
    (h : x^2+y^2 = x^2+v^2) : y = v ∨ y = -v := by
  have hz : (y-v)*(y+v)=0 := by nlinarith
  rcases mul_eq_zero.mp hz with h1 | h2
  · left; omega
  · right; omega

theorem same_anchor_vertical (a b d : ℤ) (ha : a ≠ 0)
    (h : a*b = a*d) : b=d := by
  have hz : a*(b-d)=0 := by linear_combination h
  rcases mul_eq_zero.mp hz with h1 | h2
  · exact (ha h1).elim
  · omega

theorem paired_anchor_divides_step (d c R x : ℤ)
    (h1 : d ∣ c+R*x) (h2 : d ∣ c+R*(x+1)) : d ∣ R := by
  rcases h1 with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  refine ⟨b-a, ?_⟩
  calc
    R = (c+R*(x+1))-(c+R*x) := by ring
    _ = d*b-d*a := by rw [ha, hb]
    _ = d*(b-a) := by ring

theorem two_row_gram_expansion (a b x y u v : ℤ) :
    (a*x+b*u)^2 + (a*y+b*v)^2 =
      a^2*(x^2+y^2) + b^2*(u^2+v^2) + 2*a*b*(x*u+y*v) := by
  ring

end Fleet661GaussianContent
