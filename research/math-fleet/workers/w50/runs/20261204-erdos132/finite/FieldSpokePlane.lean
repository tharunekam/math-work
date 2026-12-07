import FieldSpokeFamily
import PlanarGram

namespace Erdos132.FieldSpoke.PlaneFrame
open Erdos132.PlanarGram (Plane sqDist sqDist_coords)
open Erdos132.FourCoefficient

/-- Squared distances in the units of the field chart. -/
noncomputable def length (s : ℝ) (a b : Plane) : ℝ := sqDist a b / s

noncomputable def projection (s : ℝ) (a b p : Plane) : ℝ :=
  length s a b + length s a p - length s b p

noncomputable def gram (s : ℝ) (a b c : Plane) : ℝ :=
  4 * length s a b * length s a c - (projection s a b c)^2

noncomputable def determinant (a b c : Plane) : ℝ :=
  (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)

theorem gram_identity (s : ℝ) (a b c : Plane) :
    gram s a b c = 4*(determinant a b c)^2*(s⁻¹)^2 := by
  simp only [gram,projection,length,determinant,sqDist_coords,div_eq_mul_inv]
  ring

theorem gram_ne_zero {s : ℝ} {a b c : Plane} (scale_ne : s≠0)
    (noncollinear : determinant a b c≠0) : gram s a b c≠0 := by
  rw [gram_identity]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 noncollinear))
    (pow_ne_zero 2 (inv_ne_zero scale_ne))

/-- The degree-three expression computed as radiusNumerator is the actual
first range times the normalized Gram determinant. -/
theorem radius_identity (s : ℝ) (a b c p : Plane) :
    length s a c * (projection s a b p)^2 -
      projection s a b c * projection s a b p * projection s a c p +
      length s a b * (projection s a c p)^2 = gram s a b c * length s a p := by
  simp only [gram,projection,length,sqDist_coords,div_eq_mul_inv]
  ring

/-- All ranges from an exterior point are recovered using one anchor triple,
regardless of whether that point is its circumcentre. -/
theorem spoke_identity (s : ℝ) (a b c p q : Plane) :
    gram s a b c * length s a p + gram s a b c * length s a q -
      (2*length s a c*projection s a b p-projection s a b c*projection s a c p)*
        projection s a b q -
      (2*length s a b*projection s a c p-projection s a b c*projection s a b p)*
        projection s a c q = gram s a b c * length s p q := by
  simp only [gram,projection,length,sqDist_coords,div_eq_mul_inv]
  ring

theorem centre_projections {s : ℝ} {a b c p : Plane}
    (ab : length s a p=length s b p) (ac : length s a p=length s c p) :
    projection s a b p=length s a b ∧ projection s a c p=length s a c := by
  constructor
  · simp [projection,ab]
  · simp [projection,ac]

end Erdos132.FieldSpoke.PlaneFrame

#print axioms Erdos132.FieldSpoke.PlaneFrame.gram_identity
#print axioms Erdos132.FieldSpoke.PlaneFrame.gram_ne_zero
#print axioms Erdos132.FieldSpoke.PlaneFrame.radius_identity
#print axioms Erdos132.FieldSpoke.PlaneFrame.spoke_identity
#print axioms Erdos132.FieldSpoke.PlaneFrame.centre_projections
