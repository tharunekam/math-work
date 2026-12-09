import FiveFiniteGenericCoordinates
import FiveAffinePrincipalSupport
import FivePointProductBaseChange

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- A genuine geometric affine torsion relation and all of its point
coordinates descend together to one actual finite coefficient field. -/
theorem finite_generic_affine_torsion_coordinates {K Ω ι : Type*}
    [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Fintype ι]
    (P : K[X]) (u v : ι → Ω)
    (points : ∀ j, (v j) ^ 2 = (P.map (algebraMap K Ω)).eval (u j))
    (m : ℕ)
    (principal :
      ((∏ j, pointIdeal (P.map (algebraMap K Ω)) (u j) (v j)) ^ m).IsPrincipal) :
    ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧
      ∃ u' v' : ι → F,
        (∀ j, (u' j : Ω) = u j) ∧ (∀ j, (v' j : Ω) = v j) ∧
        (∀ j, (v' j) ^ 2 = (P.map (algebraMap K F)).eval (u' j)) ∧
        ((∏ j, pointIdeal (P.map (algebraMap K F)) (u' j) (v' j)) ^ m).IsPrincipal := by
  let PΩ := P.map (algebraMap K Ω)
  let J := ∏ j, pointIdeal PΩ (u j) (v j)
  obtain ⟨coefficients, descend⟩ :=
    finite_support_for_affine_principality PΩ (J ^ m) principal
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
    rw [point_product_basechange]
    simp only [abscissae, ordinates]
    rfl
  have matching_power :
      (I ^ m).map (doubleCoverMap F.val.toRingHom PF PΩ polynomial) = J ^ m := by
    rw [Ideal.map_pow, matching]
  exact ⟨F, finite, u', v', abscissae, ordinates, point_relations,
    descend F F.val.toRingHom PF polynomial (I ^ m) matching_power captured⟩

#print axioms finite_generic_affine_torsion_coordinates

end
end BealCM.FiveFibre.GeometricOdd
