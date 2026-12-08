import Mathlib

namespace Erdos132.SplitArea

/-- Equal legs in a binary quadratic form force a discriminant square. -/
theorem equal_leg_discriminant {K : Type*} [CommRing K]
    (A B C x y u v D W : K)
    (hx : A*x^2+B*x*y+C*y^2=D)
    (hu : A*u^2+B*u*v+C*v^2=D)
    (hw : A*(x-u)^2+B*(x-u)*(y-v)+C*(y-v)^2=W) :
    W*(4*D-W)=(4*A*C-B^2)*(x*v-y*u)^2 := by
  rw [← hw]
  have h : A*x^2+B*x*y+C*y^2 = A*u^2+B*u*v+C*v^2 := hx.trans hu.symm
  rw [← hx]
  linear_combination 2*(A*(x-u)^2+B*(x-u)*(y-v)+C*(y-v)^2)*h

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
  constructor <;> intro h <;> linarith only [show (2*x+y)^2+7*y^2=4*(x^2+x*y+2*y^2) by ring, h]

end Erdos132.SplitArea
#print axioms Erdos132.SplitArea.equal_leg_discriminant
#print axioms Erdos132.SplitArea.integral_norm_chord
#print axioms Erdos132.SplitArea.integral_norm_representation
