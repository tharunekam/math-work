import Mathlib

/-! Integer arithmetic used in the exact three-norm formula. The finite
field orbit argument and graph assembly remain separate. -/
namespace Erdos552.FirstOrbitCollision

theorem norm_minus_bound (u v : ℤ) (hu : 0 ≤ u) (huv : u ≤ v) :
    u*u-u*v+v*v ≤ v*v := by
  have h := mul_nonneg hu (sub_nonneg.mpr huv)
  nlinarith

theorem norm_upper (u v p : ℤ) (hu : u*u < p) (hv : v*v < p) :
    u*u+u*v+v*v < 3*p := by
  nlinarith [sq_nonneg (u-v)]

theorem norm_three_inverse (u v a b : ℤ)
    (ha : v-u = 3*a) (hb : 2*u+v = 3*b) :
    u*u+u*v+v*v = 3*(a*a+a*b+b*b) := by
  have hu : u = b-a := by omega
  have hv : v = 2*a+b := by omega
  rw [hu, hv]
  ring

end Erdos552.FirstOrbitCollision

#print axioms Erdos552.FirstOrbitCollision.norm_minus_bound
#print axioms Erdos552.FirstOrbitCollision.norm_upper
#print axioms Erdos552.FirstOrbitCollision.norm_three_inverse
