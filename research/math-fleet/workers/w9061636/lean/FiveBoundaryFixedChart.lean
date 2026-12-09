import FiveExceptionalFixedChart
import FiveBoundaryPrimePoint

namespace BealCM.FiveFibre.ProjectiveCorrespondence

open BealCM.RealCorrespondence
noncomputable section

/-- The affine reciprocal coordinate used in the global divisor
construction is the same fixed-infinity coordinate used in the local
exceptional-fibre calculation. -/
theorem fixed_affine_reciprocal_coordinate
    {F : Type*} [Field F]
    (scale uniformizer center exceptional z : F)
    (nonzero : uniformizer ≠ 0) (finite : z - exceptional ≠ 0) :
    scale / uniformizer ^ 2 +
        (scale * (exceptional - center) / uniformizer ^ 2) / (z - exceptional) =
      scale * (z - center) / (uniformizer ^ 2 * (z - exceptional)) := by
  field_simp [nonzero, finite]
  ring

/-- Every finite geometric point over the exceptional first branch
has a nonintegral fixed-infinity abscissa for the actual coefficient
valuation. -/
theorem exceptional_reciprocal_point_nonintegral
    {R κ F : Type*} [CommRing R] [IsDomain R]
    [Field κ] [CharP κ 5] [Field F]
    (red : R →+* κ) [IsLocalHom red] (f : R →+* F)
    (embedding : Function.Injective f)
    (k rho e fiveFactor uniformizer scale center : R) (z : F)
    (five : (5 : R) = uniformizer ^ 8 * fiveFactor)
    (uniformizer_nonzero : uniformizer ≠ 0) (five_factor_nonzero : fiveFactor ≠ 0)
    (parameter_nonzero : k ≠ 0)
    (uniformizer_residue : red uniformizer = 0) (real_root : red rho = 2)
    (scale_unit : red scale ≠ 0) (center_unit : red center ≠ 0)
    (finite : z - f (125 * k ^ 2 * e) ≠ 0)
    (relation : correspondence (f (5 * k)) (f (uniformizer ^ 4 * rho))
      (f (125 * k ^ 2 * e)) 0 z = 0) :
    ¬ ∃ x : R, f x =
      f scale / (f uniformizer) ^ 2 +
        (f scale * (f (125 * k ^ 2 * e) - f center) /
          (f uniformizer) ^ 2) / (z - f (125 * k ^ 2 * e)) := by
  have image_nonzero : f uniformizer ≠ 0 := by
    simpa only [map_zero] using embedding.ne uniformizer_nonzero
  rw [fixed_affine_reciprocal_coordinate (f scale) (f uniformizer)
    (f center) (f (125 * k ^ 2 * e)) z image_nonzero finite]
  exact exceptional_fixed_chart_nonintegral red f embedding k rho e fiveFactor
    uniformizer scale center z five uniformizer_nonzero five_factor_nonzero
    parameter_nonzero uniformizer_residue real_root scale_unit center_unit finite relation

#print axioms fixed_affine_reciprocal_coordinate
#print axioms exceptional_reciprocal_point_nonintegral

end
end BealCM.FiveFibre.ProjectiveCorrespondence
