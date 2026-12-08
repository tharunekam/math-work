import Mathlib

namespace Fleet661Circumcircle

/-- Squared length of the integral doubled-center numerator. -/
theorem numerator_norm (u v s t : ℤ) :
    ((u^2+v^2)*t-(s^2+t^2)*v)^2 +
      (u*(s^2+t^2)-s*(u^2+v^2))^2 =
    (u^2+v^2)*(s^2+t^2)*((u-s)^2+(v-t)^2) := by
  ring

/-- The arithmetic circle embedding identity. -/
theorem embed_norm (d x y w z : ℤ)
    (h : w*x+z*y=d*(x^2+y^2)) :
    (2*d*x-w)^2+(2*d*y-z)^2=w^2+z^2 := by
  linear_combination (-4*d)*h

/-- The embedding is injective if the triangle determinant is nonzero. -/
theorem embed_injective (d w z : ℤ) (hd : d ≠ 0) :
    Function.Injective (fun p : ℤ × ℤ => (2*d*p.1-w, 2*d*p.2-z)) := by
  intro a b h
  have hx : 2*d*a.1-w = 2*d*b.1-w := congrArg Prod.fst h
  have hy : 2*d*a.2-z = 2*d*b.2-z := congrArg Prod.snd h
  have h1 : 2*d*(a.1-b.1)=0 := by linear_combination hx
  have h2 : 2*d*(a.2-b.2)=0 := by linear_combination hy
  have h0 : 2*d ≠ 0 := mul_ne_zero (by norm_num) hd
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h0))
    (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h0))

end Fleet661Circumcircle
