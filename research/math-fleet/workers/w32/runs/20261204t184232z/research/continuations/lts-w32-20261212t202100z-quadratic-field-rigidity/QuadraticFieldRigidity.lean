import FormalConjectures.ErdosProblems.«661»
import Mathlib

/-! # Quadratic field rigidity and ramified layer identities

Elementary algebra for the balanced cross-distance research packet.
-/

namespace Fleet661QuadraticFieldRigidity

/-- Cross-distance double differences recover the mixed Gram form. -/
theorem cross_difference (tx ty ux uy vx vy : ℝ) :
    ((tx+ux-vx)^2+(ty+uy-vy)^2) -
      ((tx+ux)^2+(ty+uy)^2) -
      ((tx-vx)^2+(ty-vy)^2) + (tx^2+ty^2) =
      -2*(ux*vx+uy*vy) := by ring

/-- The quadratic part and linear part determine all single-pin differences. -/
theorem pin_difference (tx ty ux uy vx vy x y : ℝ) :
    (tx+x*ux+y*vx)^2+(ty+x*uy+y*vy)^2-(tx^2+ty^2) =
      x^2*(ux^2+uy^2)+2*x*y*(ux*vx+uy*vy)+y^2*(vx^2+vy^2)+
        2*x*(tx*ux+ty*uy)+2*y*(tx*vx+ty*vy) := by ring

/-- Completing the square isolates the determinant of the metric. -/
theorem gram_squareclass_identity (a b c x y : ℚ) :
    a*(a*x^2+2*b*x*y+c*y^2) =
      (a*x+b*y)^2+(a*c-b^2)*y^2 := by ring

/-- The base squared label is recovered from the linear coefficients. -/
theorem base_norm_identity (a b c x y h k : ℚ)
    (hh : a*x+b*y=h) (hk : b*x+c*y=k) :
    (a*c-b^2)*(a*x^2+2*b*x*y+c*y^2) =
      c*h^2-2*b*h*k+a*k^2 := by
  rw [← hh, ← hk]
  ring

/-- Actual layer collisions impose the factor product, not just a residue. -/
theorem layer_factor (d x x' j k : ℤ)
    (h : x^2+d*(2*j-1)^2=x'^2+d*(2*k-1)^2) :
    (x-x')*(x+x')=4*d*(k-j)*(k+j-1) := by
  linear_combination h

/-- A factor pair transports one actual label across adjacent odd layers. -/
theorem adjacent_layer (d j u v : ℤ) (h : u*v=2*d*j) :
    (u+v)^2+d*(2*j-1)^2=(u-v)^2+d*(2*j+1)^2 := by
  linear_combination 4*h

end Fleet661QuadraticFieldRigidity
