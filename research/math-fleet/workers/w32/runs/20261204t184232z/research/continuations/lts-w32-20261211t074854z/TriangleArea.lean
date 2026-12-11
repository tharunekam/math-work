import Mathlib

namespace Fleet661

/-- First Cramer numerator for two equal-radius lattice secants. -/
theorem triangle_cramer_x {R : Type*} [CommRing R]
    (a b q x y u v : R)
    (h1 : 2*(a*x+b*y)=q*(x^2+y^2))
    (h2 : 2*(a*u+b*v)=q*(u^2+v^2)) :
    2*(x*v-y*u)*a=q*((x^2+y^2)*v-(u^2+v^2)*y) := by
  linear_combination v*h1-y*h2

/-- Second Cramer numerator for two equal-radius lattice secants. -/
theorem triangle_cramer_y {R : Type*} [CommRing R]
    (a b q x y u v : R)
    (h1 : 2*(a*x+b*y)=q*(x^2+y^2))
    (h2 : 2*(a*u+b*v)=q*(u^2+v^2)) :
    2*(x*v-y*u)*b=q*((u^2+v^2)*x-(x^2+y^2)*u) := by
  linear_combination x*h2-u*h1

/-- Odd modulus and a primitive numerator imply determinant divisibility. -/
theorem triangle_det_dvd (a b q x y u v s t k l m : ℤ)
    (h1 : 2*(a*x+b*y)=q*(x^2+y^2))
    (h2 : 2*(a*u+b*v)=q*(u^2+v^2))
    (hc : a*s+b*t+q*k=1) (ho : 2*l+q*m=1) :
    q ∣ x*v-y*u := by
  have hx := triangle_cramer_x a b q x y u v h1 h2
  have hy := triangle_cramer_y a b q x y u v h1 h2
  have hd : 2*(x*v-y*u)=q*(s*((x^2+y^2)*v-(u^2+v^2)*y)+
      t*((u^2+v^2)*x-(x^2+y^2)*u)+2*k*(x*v-y*u)) := by
    linear_combination s*hx+t*hy-2*(x*v-y*u)*hc
  refine ⟨l*(s*((x^2+y^2)*v-(u^2+v^2)*y)+
    t*((u^2+v^2)*x-(x^2+y^2)*u)+2*k*(x*v-y*u))+m*(x*v-y*u), ?_⟩
  linear_combination l*hd-(x*v-y*u)*ho

/-- Complex multiplication scales a planar determinant by squared norm. -/
theorem triangle_gaussian_det_scale {R : Type*} [CommRing R]
    (a b x y u v : R) :
    (a*x-b*y)*(a*v+b*u)-(a*y+b*x)*(a*u-b*v)=
      (a^2+b^2)*(x*v-y*u) := by
  ring

/-- Actual fourfold equal-radius pattern after clearing the rational center. -/
theorem partial_moduli_fourfold {R : Type*} [CommRing R] (q : R) :
    (q^2-2)^2+(3*q)^2=(q^2-2)^2+(3*q-6*q)^2 ∧
    (q^2-2)^2+(3*q)^2=(q^2-2-2*q^2)^2+(3*q-2*q)^2 ∧
    (q^2-2)^2+(3*q)^2=(q^2-2-2*q^2)^2+(3*q-4*q)^2 := by
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · ring

end Fleet661
