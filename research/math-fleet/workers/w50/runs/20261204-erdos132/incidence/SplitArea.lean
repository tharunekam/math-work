import Mathlib

namespace Erdos132.SplitArea

/-- Equal legs in a binary quadratic form force a discriminant square. -/
theorem equal_leg_discriminant {K : Type*} [CommRing K]
    (A B C x y u v D W : K)
    (hx : A*x^2+B*x*y+C*y^2=D)
    (hu : A*u^2+B*u*v+C*v^2=D)
    (hw : A*(x-u)^2+B*(x-u)*(y-v)+C*(y-v)^2=W) :
    W*(4*D-W)=(4*A*C-B^2)*(x*v-y*u)^2 := by
  have h :
      (A*x^2+B*x*y+C*y^2 + (A*u^2+B*u*v+C*v^2) -
        (A*(x-u)^2+B*(x-u)*(y-v)+C*(y-v)^2))^2 +
      (4*A*C-B^2)*(x*v-y*u)^2 =
      4*(A*x^2+B*x*y+C*y^2)*(A*u^2+B*u*v+C*v^2) := by ring
  rw [hx, hu, hw] at h
  linear_combination -h

/-- Integral norm x²+xy+2y², with its exact squareclass 7. -/
theorem integral_norm_chord (x y u v D W : ℤ)
    (hx : x^2+x*y+2*y^2=D)
    (hu : u^2+u*v+2*v^2=D)
    (hw : (x-u)^2+(x-u)*(y-v)+2*(y-v)^2=W) :
    ∃ z : ℤ, W*(4*D-W)=7*z^2 := by
  refine ⟨x*v-y*u, ?_⟩
  have h := equal_leg_discriminant (1:ℤ) 1 2 x y u v D W
    (by simpa using hx) (by simpa using hu) (by simpa using hw)
  norm_num at h
  exact h

/-- Exact representation enumeration: completing the square is reversible. -/
theorem integral_norm_representation (x y D : ℤ) :
    x^2+x*y+2*y^2=D ↔ (2*x+y)^2+7*y^2=4*D := by
  have h : (2*x+y)^2+7*y^2=4*(x^2+x*y+2*y^2) := by ring
  rw [h]
  omega

/-- A field-valued metric squareclass test, assuming the Gram discriminant is nonzero. -/
theorem chord_squareclass {K : Type*} [Field K]
    (A B C x y u v D W : K)
    (hdisc : 4*A*C-B^2 ≠ 0)
    (hx : A*x^2+B*x*y+C*y^2=D)
    (hu : A*u^2+B*u*v+C*v^2=D)
    (hw : A*(x-u)^2+B*(x-u)*(y-v)+C*(y-v)^2=W) :
    ∃ z : K, W*(4*D-W)/(4*A*C-B^2)=z^2 := by
  refine ⟨x*v-y*u, (div_eq_iff hdisc).2 ?_⟩
  rw [mul_comm ((x*v-y*u)^2)]
  exact equal_leg_discriminant A B C x y u v D W hx hu hw

end Erdos132.SplitArea
#print axioms Erdos132.SplitArea.equal_leg_discriminant
#print axioms Erdos132.SplitArea.integral_norm_chord
#print axioms Erdos132.SplitArea.integral_norm_representation

#print axioms Erdos132.SplitArea.chord_squareclass
