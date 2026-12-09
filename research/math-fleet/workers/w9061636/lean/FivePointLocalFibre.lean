import FivePointLocalOrder

open Polynomial

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

/-- The kernel of the actual local evaluation is the extended
source-point ideal in its point localization. -/
theorem point_local_evaluation_kernel
    {k : Type*} [Field k] (P : k[X]) (u v : k) (point : v ^ 2 = P.eval u)
    (red : pointLocalOrder P u v point →+* k) [IsLocalHom red] :
    (pointIdeal P u v).map
        (algebraMap (doubleCover P) (pointLocalOrder P u v point)) =
      RingHom.ker red := by
  let A := pointLocalOrder P u v point
  letI : (pointIdeal P u v).IsMaximal := point_maximal P u v point
  have kernel : RingHom.ker red = IsLocalRing.maximalIdeal A := by
    ext a
    change red a = 0 ↔ ¬ IsUnit a
    rw [← isUnit_map_iff red a, isUnit_iff_ne_zero]
    simp only [not_not]
  rw [kernel]
  exact IsLocalization.AtPrime.map_eq_maximalIdeal (pointIdeal P u v) A

/-- A split fibre over the actual local evaluation is the split
extension of the original affine point ideal along the first map. -/
theorem point_local_normalization_source_fibre
    {k D : Type*} [Field k] [CommRing D]
    (P : k[X]) (u v : k) (point : v ^ 2 = P.eval u)
    (red : pointLocalOrder P u v point →+* k) [IsLocalHom red]
    (extension : pointLocalOrder P u v point →+* D)
    (e₀ e₁ : D →+* k)
    (split : (RingHom.ker red).map extension =
      RingHom.ker e₀ * RingHom.ker e₁) :
    (pointIdeal P u v).map
        (extension.comp (algebraMap (doubleCover P) (pointLocalOrder P u v point))) =
      RingHom.ker e₀ * RingHom.ker e₁ := by
  rw [← Ideal.map_map, point_local_evaluation_kernel P u v point red]
  exact split

#print axioms point_local_evaluation_kernel
#print axioms point_local_normalization_source_fibre

end
end BealCM.FiveFibre.ProjectiveCorrespondence
