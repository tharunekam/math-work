import Init.Data.Rat.Lemmas

namespace W122.FullDescent

theorem chord_square (r e u v w m n : Rat)
    (h : (e-u)*(e-v)*(e-w) = r-(m*e+n)^2) (he : r=0) :
    (u-e)*(v-e)*(w-e)=(m*e+n)^2 := by grind

theorem rational_height_identity (a b c u q y : Rat)
    (h : q^4*y^2=q*(q+a*u)*(q+b*u)*(q+c*u)) :
    (q^2*y)^2=q*(q+a*u)*(q+b*u)*(q+c*u) := by grind

theorem conic_line (a b c t v w s x y h m : Rat) :
    a*(h*t-m*s)^2+b*(h*v-m*x)^2+c*(h*w-m*y)^2 =
    h^2*(a*t^2+b*v^2+c*w^2)-2*h*m*(a*t*s+b*v*x+c*w*y)
        +m^2*(a*s^2+b*x^2+c*y^2) := by grind

theorem second_conic_point (a b c t v w s x y h m : Rat)
    (h0 : a*t^2+b*v^2+c*w^2=0) (hh : h=a*s^2+b*x^2+c*y^2)
    (hm : m=2*(a*t*s+b*v*x+c*w*y)) :
    a*(h*t-m*s)^2+b*(h*v-m*x)^2+c*(h*w-m*y)^2=0 := by
  have H := conic_line a b c t v w s x y h m
  rw [h0, ← hh] at H
  grind

theorem lift_cover (x e f d b t u v : Rat)
    (hx : x=e*t^2+d*u^2) (hy : x=f*t^2+b*v^2) :
    (e-f)*t^2+d*u^2-b*v^2=0 := by grind

#print axioms chord_square
#print axioms rational_height_identity
#print axioms conic_line
#print axioms second_conic_point
#print axioms lift_cover

end W122.FullDescent
