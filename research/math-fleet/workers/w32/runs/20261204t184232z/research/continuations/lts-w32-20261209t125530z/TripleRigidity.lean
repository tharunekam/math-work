import Mathlib

namespace Fleet661

/-- Research only: eliminating the two gaps in the adjacent-pair case. -/
theorem orbit_triple_adjacent_radial (a b c p q : ℝ)
    (hD : p+q = 2*(c-b)) (hG : p-q = 4*a)
    (hm : p^2/2+p*q+q^2 = 4*a*b) :
    4*a^2-4*a*(b+c)+5*(c-b)^2 = 0 := by
  have hp : p = c-b+2*a := by linarith
  have hq : q = c-b-2*a := by linarith
  rw [hp, hq] at hm
  nlinarith [hm]

/-- Research only: eliminating gaps in the outer-pair case. -/
theorem orbit_triple_outer_radial (a b c p q : ℝ)
    (hp : p = 2*(c-b)) (hq : q = 2*a-(c-b))
    (hm : (p^2+q^2)/2 = 4*a*b) :
    4*a^2-4*a*(b+c)+5*(c-b)^2 = 0 := by
  rw [hp, hq] at hm
  nlinarith [hm]

/-- Research only: completed square for the radial condition. -/
theorem orbit_triple_radial_discriminant (a b c : ℝ)
    (h : 4*a^2-4*a*(b+c)+5*(c-b)^2 = 0) :
    (2*a-b-c)^2 = (b+c)^2-5*(c-b)^2 := by
  nlinarith [h]

end Fleet661
