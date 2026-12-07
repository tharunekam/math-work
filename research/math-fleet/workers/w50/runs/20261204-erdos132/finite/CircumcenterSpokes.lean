import PlanarGram
import Mathlib.Tactic.LinearCombination

namespace Erdos132.CircumcenterSpokes
open Erdos132.PlanarGram

/-- The determinant of the mixed Gram matrix of three vectors against
three vectors vanishes in a plane. The first two rows and columns use
the same sides of the anchor triangle. -/
theorem mixed (a b c x p : Plane) :
    let A := sqDist a b
    let C := sqDist a c
    let T := A+C-sqDist b c
    let X := sqDist a x
    let Y := sqDist a p
    let U := A+X-sqDist b x
    let V := C+X-sqDist c x
    let W := A+Y-sqDist b p
    let Z := C+Y-sqDist c p
    (4*A*C-T^2)*(X+Y-sqDist x p) =
      (2*C*U-T*V)*W+(2*A*V-T*U)*Z := by
  simp only [sqDist_coords]
  ring

/-- Three equal old spokes determine the squared distance from their common
center to every other point with known distances to the same anchors. -/
theorem pinned (a b c x p : Plane) (R : ℝ)
    (ha : sqDist a x=R) (hb : sqDist b x=R) (hc : sqDist c x=R) :
    let A := sqDist a b
    let C := sqDist a c
    let T := A+C-sqDist b c
    let Y := sqDist a p
    (4*A*C-T^2)*(R+Y-sqDist x p) =
      C*(2*A-T)*(A+Y-sqDist b p)+A*(2*C-T)*(C+Y-sqDist c p) := by
  have h := mixed a b c x p
  dsimp only at h ⊢
  rw [ha,hb,hc] at h
  linear_combination h

/-- The three side lengths themselves must satisfy the circumradius equation. -/
theorem triangle (a b c x : Plane) (R : ℝ)
    (ha : sqDist x a=R) (hb : sqDist x b=R) (hc : sqDist x c=R) :
    let A := sqDist a b
    let B := sqDist b c
    let C := sqDist a c
    R*(2*A*B+2*A*C+2*B*C-A^2-B^2-C^2) = A*B*C := by
  have h := gram_eq_zero x a b c
  rw [ha,hb,hc] at h
  unfold gramPolynomial at h
  dsimp only at h ⊢
  linear_combination (1/2:ℝ)*h

end Erdos132.CircumcenterSpokes
#print axioms Erdos132.CircumcenterSpokes.mixed
#print axioms Erdos132.CircumcenterSpokes.pinned
#print axioms Erdos132.CircumcenterSpokes.triangle
