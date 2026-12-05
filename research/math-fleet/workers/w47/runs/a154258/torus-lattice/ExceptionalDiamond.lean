module

public import Mathlib.Tactic.Ring

public section
namespace A154258.Torus

/-- The singular diamond splits after the degree-two monomial substitution
x=u*v and y=u/v, and clearing the invertible factor u*v. -/
theorem exceptional_diamond_factorization {K : Type*} [CommRing K]
    (A B i e u v : K) (hi : i^2 = -1) (he : e^2 = 1) :
    A^2*u^2*v^2 + u^2 + v^2 + B^2 + (2*A*B+2*e)*u*v =
    (A*u*v+B+i*(u+e*v))*(A*u*v+B-i*(u+e*v)) := by
  calc
    _ = (A*u*v+B)^2 + (u^2 + 2*e*u*v + e^2*v^2) := by rw [he]; ring
    _ = (A*u*v+B)^2 - i^2*(u+e*v)^2 := by rw [hi]; ring
    _ = _ := by ring

/-- The quartic discriminant factors into the two branch quadratics. -/
theorem diamond_discriminant {K : Type*} [CommRing K] (a b c x : K) :
    (a*x^2 - c*x + b)^2 - 4*x^2 =
    (a*x^2-(c-2)*x+b)*(a*x^2-(c+2)*x+b) := by ring

end A154258.Torus

#print axioms A154258.Torus.exceptional_diamond_factorization
#print axioms A154258.Torus.diamond_discriminant
