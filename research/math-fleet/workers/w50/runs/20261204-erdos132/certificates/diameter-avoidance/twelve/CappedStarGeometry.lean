import PlanarGram
import Mathlib.Tactic

namespace Erdos132.CappedStarGeometry

open Erdos132.PlanarGram (Plane sqDist sqDist_coords)

def affineRow (A C m12 m0i m1i m2i v0 v1 v2 vi : ℝ) : ℝ :=
  let T := A+C-m12
  let G := 4*A*C-T^2
  let U := A+v0-v1
  let V := C+v0-v2
  let W := A+m0i-m1i
  let Z := C+m0i-m2i
  G*(vi-v0-m0i) + (2*C*W-T*Z)*U + (2*A*Z-T*W)*V

def normRow (A C m12 v0 v1 v2 : ℝ) : ℝ :=
  let T := A+C-m12
  let G := 4*A*C-T^2
  let U := A+v0-v1
  let V := C+v0-v2
  C*U^2 - T*U*V + A*V^2 - G*v0

set_option maxHeartbeats 0

private theorem affine_scale (A C d e f g u v w z k : ℝ) :
    affineRow (A*k) (C*k) (d*k) (e*k) (f*k) (g*k) (u*k) (v*k) (w*k) (z*k) =
      affineRow A C d e f g u v w z * k^3 := by
  unfold affineRow
  ring

private theorem norm_scale (A C d u v w k : ℝ) :
    normRow (A*k) (C*k) (d*k) (u*k) (v*k) (w*k) = normRow A C d u v w * k^3 := by
  unfold normRow
  ring

private theorem physical_affine (o a b i p : Plane) :
    affineRow (sqDist o a) (sqDist o b) (sqDist a b) (sqDist o i) (sqDist a i)
      (sqDist b i) (sqDist p o) (sqDist p a) (sqDist p b) (sqDist p i) = 0 := by
  unfold affineRow
  simp only [sqDist_coords]
  ring

private theorem physical_norm (o a b p : Plane) :
    normRow (sqDist o a) (sqDist o b) (sqDist a b)
      (sqDist p o) (sqDist p a) (sqDist p b) = 0 := by
  unfold normRow
  simp only [sqDist_coords]
  ring

/-- Differences between the normalized outsider spokes and the old squared
lengths satisfy the affine Gram row at every old site. -/
theorem source_row (o a b i p : Plane) (s : ℝ) :
    affineRow (sqDist o a / s) (sqDist o b / s) (sqDist a b / s) (sqDist o i / s)
      (sqDist a i / s) (sqDist b i / s) (sqDist p o / s) (sqDist p a / s)
      (sqDist p b / s) (sqDist p i / s) = 0 := by
  simp only [div_eq_mul_inv,affine_scale,physical_affine,zero_mul]

/-- The same physical observer satisfies the normalized quadratic Gram row. -/
theorem norm_row (o a b p : Plane) (s : ℝ) :
    normRow (sqDist o a / s) (sqDist o b / s) (sqDist a b / s)
      (sqDist p o / s) (sqDist p a / s) (sqDist p b / s) = 0 := by
  simp only [div_eq_mul_inv,norm_scale,physical_norm,zero_mul]

#print axioms Erdos132.CappedStarGeometry.source_row
#print axioms Erdos132.CappedStarGeometry.norm_row

end Erdos132.CappedStarGeometry
