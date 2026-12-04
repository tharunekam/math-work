import AnchorGram

namespace Erdos132.Seven

open Erdos132.PlanarGram

/-- For an equilateral anchor triangle of squared side a, the two
radius-sqrt(a) circles about its second and third vertices have only
codes with first squared length 0 or 3*a. -/
theorem equilateral_extension (o u v z : Plane) {a : ℝ} (ha : 0 < a)
    (hou : sqDist o u = a) (hov : sqDist o v = a) (huv : sqDist u v = a)
    (huz : sqDist u z = a) (hvz : sqDist v z = a) :
    sqDist o z = 0 ∨ sqDist o z = 3*a := by
  have h := extension_residual o u v z
  rw [hou,hov,huv,huz,hvz] at h
  simp only [residual,ipCode] at h
  have relation : a * (sqDist o z * (sqDist o z - 3*a)) = 0 := by
    linarith only [h]
  have roots := mul_eq_zero.mp ((mul_eq_zero.mp relation).resolve_left ha.ne')
  exact roots.imp_right sub_eq_zero.mp

end Erdos132.Seven

#print axioms Erdos132.Seven.equilateral_extension
