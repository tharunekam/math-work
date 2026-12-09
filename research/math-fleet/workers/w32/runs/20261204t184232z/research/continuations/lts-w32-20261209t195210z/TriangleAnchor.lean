import Mathlib

namespace Fleet661

/-- Two primitive-compatible bisector directions at a pin are aligned modulo L. -/
theorem triangle_direction_alignment (L x y dx dy ex ey r s t : ℤ)
    (hbez : r*x+s*y+t*L=1)
    (hd : L ∣ dx*y-dy*x) (he : L ∣ ex*y-ey*x) :
    L ∣ dx*ey-dy*ex := by
  obtain ⟨u, hu⟩ := hd
  obtain ⟨v, hv⟩ := he
  refine ⟨r*(ex*u-dx*v)+s*(ey*u-dy*v)+t*(dx*ey-dy*ex), ?_⟩
  linear_combination -(dx*ey-dy*ex)*hbez+(r*ex+s*ey)*hu-(r*dx+s*dy)*hv

/-- The determinant constraint from an integral reflected target, after Bezout. -/
theorem triangle_reflection_offset (L dx dy D r s t : ℤ)
    (hbez : 2*r*dx+2*s*dy+t*L=1)
    (hx : L ∣ 2*dx*D) (hy : L ∣ 2*dy*D) :
    L ∣ D := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  refine ⟨r*u+s*v+t*D, ?_⟩
  linear_combination -D*hbez+r*hu+s*hv

/-- The determinant and dot product recover the product of two squared norms. -/
theorem triangle_direction_area (dx dy ex ey : ℤ) :
    (dx*ey-dy*ex)^2+(dx*ex+dy*ey)^2=(dx^2+dy^2)*(ex^2+ey^2) := by
  ring

/-- Differences of integral reflection anchors have norm divisible by the denominator. -/
theorem triangle_anchor_norm (q dx dy x y r s : ℤ)
    (hbez : r*dx+s*q=1)
    (hnorm : q ∣ dx^2+dy^2)
    (hdet : q ∣ dx*y-dy*x) :
    q ∣ x^2+y^2 := by
  obtain ⟨u, hu⟩ := hnorm
  obtain ⟨v, hv⟩ := hdet
  have h : dx^2*(x^2+y^2)=q*(u*x^2+v*(dx*y+dy*x)) := by
    linear_combination x^2*hu+(dx*y+dy*x)*hv
  refine ⟨r^2*(u*x^2+v*(dx*y+dy*x))+(2*r*dx*s+s^2*q)*(x^2+y^2), ?_⟩
  calc
    x^2+y^2 = (r*dx+s*q)^2*(x^2+y^2) := by rw [hbez]; ring
    _ = _ := by linear_combination r^2*h

end Fleet661
