import FiveFiniteGenericCoordinates
import FiveCurvePrincipalSupport

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- A principal-power relation for a finite geometric point divisor on
the actual ordinate open descends, with all point coordinates, to one
actual finite coefficient field. -/
theorem finite_generic_point_torsion_support {K Ω Bopen ι : Type*}
    [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    [CommRing Bopen] [Fintype ι]
    (P : K[X])
    [Algebra (doubleCover (P.map (algebraMap K Ω))) Bopen]
    [IsLocalization.Away (ycoord (P.map (algebraMap K Ω))) Bopen]
    (u v : ι → Ω)
    (points : ∀ j, (v j) ^ 2 = (P.map (algebraMap K Ω)).eval (u j))
    (m : ℕ)
    (principal :
      (((∏ j, pointIdeal (P.map (algebraMap K Ω)) (u j) (v j)).map
        (algebraMap (doubleCover (P.map (algebraMap K Ω))) Bopen)) ^ m).IsPrincipal) :
    ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧
      ∃ u' v' : ι → F,
        (∀ j, (u' j : Ω) = u j) ∧ (∀ j, (v' j : Ω) = v j) ∧
        (∀ j, (v' j) ^ 2 = (P.map (algebraMap K F)).eval (u' j)) ∧
        (((∏ j, pointIdeal (P.map (algebraMap K F)) (u' j) (v' j)).map
          (algebraMap (doubleCover (P.map (algebraMap K F)))
            (Localization.Away (ycoord (P.map (algebraMap K F)))))) ^ m).IsPrincipal := by
  let PΩ := P.map (algebraMap K Ω)
  let J := ∏ j, pointIdeal PΩ (u j) (v j)
  have principal_power :
      ((J ^ m).map (algebraMap (doubleCover PΩ) Bopen)).IsPrincipal := by
    rw [Ideal.map_pow]
    exact principal
  obtain ⟨coefficients, descend⟩ :=
    finite_support_for_localized_principality PΩ (J ^ m) principal_power
  obtain ⟨F, finite, u', v', abscissae, ordinates, point_relations, captured⟩ :=
    finite_generic_point_coordinates P u v points coefficients
  let PF := P.map (algebraMap K F)
  let I := ∏ j, pointIdeal PF (u' j) (v' j)
  have polynomial : PF.map F.val.toRingHom = PΩ := by
    dsimp [PF, PΩ]
    rw [Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro r
    exact F.val.commutes r
  have matching : I.map (doubleCoverMap F.val.toRingHom PF PΩ polynomial) = J := by
    change (Ideal.mapHom (doubleCoverMap F.val.toRingHom PF PΩ polynomial))
      (∏ j, pointIdeal PF (u' j) (v' j)) = J
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [point_ideal_basechange, abscissae j, ordinates j]
  have matching_power :
      (I ^ m).map (doubleCoverMap F.val.toRingHom PF PΩ polynomial) = J ^ m := by
    rw [Ideal.map_pow, matching]
  have finite_principal := descend F F.val.toRingHom PF polynomial (I ^ m)
    (Localization.Away (ycoord PF)) matching_power captured
  refine ⟨F, finite, u', v', abscissae, ordinates, point_relations, ?_⟩
  simpa only [Ideal.map_pow] using finite_principal

#print axioms finite_generic_point_torsion_support

end
end BealCM.FiveFibre.GeometricOdd
