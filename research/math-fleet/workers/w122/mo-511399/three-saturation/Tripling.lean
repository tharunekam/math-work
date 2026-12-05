import Init.Data.Rat.Lemmas

namespace W122.Tripling

theorem psi_three (x a b c : Rat) :
    let f:=x^3+a*x^2+b*x+c
    let k:=3*x^2+2*a*x+b
    4*f*(a+3*x)-k^2=3*x^4+4*a*x^3+6*b*x^2+12*c*x+4*a*c-b^2 := by grind

theorem double_gap (x a f k h y u x₂ : Rat) (hy : y^2=f)
    (hk : k=2*y*u) (hh : h=4*f*(a+3*x)-k^2)
    (hx : x₂=u^2-a-2*x) : 4*f*(x-x₂)=h := by grind

theorem slope_sum (x x₂ y y₂ u v h f : Rat)
    (hy : y₂=u*(x-x₂)-y) (hv : v*(x₂-x)=y₂-y)
    (hg : h=4*f*(x-x₂)) : h*(v+u)=8*f*y := by grind

theorem triple_gap (x x₂ x₃ a u v : Rat) (hx : x₂=u^2-a-2*x)
    (hz : x₃=v^2-a-x-x₂) : x₃-x=v^2-u^2 := by grind

theorem triple_numerator (x x₃ f k h y u v : Rat)
    (hy : y^2=f) (hk : k=2*y*u) (hs : h*(v+u)=8*f*y)
    (hx : x₃-x=v^2-u^2) :
    (x-x₃)*h^2=4*f*(2*k*h-16*f^2) := by
  have h1 : h*(v-u) = 8*f*y-2*h*u := by grind
  have h2 : (h*(v+u))*(h*(v-u))=(8*f*y)*(8*f*y-2*h*u) := by rw [hs,h1]
  grind

#print axioms psi_three
#print axioms double_gap
#print axioms slope_sum
#print axioms triple_gap
#print axioms triple_numerator

end W122.Tripling
