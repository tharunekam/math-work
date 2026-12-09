import FiveFiniteAffineTorsionCoordinates
import FivePointPrincipalReduction
import FiveFiniteExtensionComplete

open Polynomial
open scoped BigOperators

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower Normalization

/-- A geometric affine principal relation among actual horizontal points
specializes to an affine principal relation over an algebraically closed
residue extension. Its generator descends to a finite field, whose
concrete complete integral closure supplies the reduction. -/
theorem geometric_horizontal_principality_reduces {R K Ωg Ωc ι : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field Ωg] [Algebra K Ωg] [Algebra.IsAlgebraic K Ωg]
    [Field Ωc] [Algebra (IsLocalRing.ResidueField R) Ωc] [IsAlgClosed Ωc]
    [Fintype ι]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (u v : ι → R) (points : ∀ j, (v j) ^ 2 = P.eval (u j))
    (principal :
      (∏ j, pointIdeal ((P.map (algebraMap R K)).map (algebraMap K Ωg))
        (algebraMap K Ωg (algebraMap R K (u j)))
        (algebraMap K Ωg (algebraMap R K (v j)))).IsPrincipal) :
    (∏ j, pointIdeal (branchPolynomial (0 : Ωc))
      (algebraMap (IsLocalRing.ResidueField R) Ωc (IsLocalRing.residue R (u j)))
      (algebraMap (IsLocalRing.ResidueField R) Ωc (IsLocalRing.residue R (v j)))).IsPrincipal := by
  let PK := P.map (algebraMap R K)
  let U : ι → Ωg := fun j => algebraMap K Ωg (algebraMap R K (u j))
  let V : ι → Ωg := fun j => algebraMap K Ωg (algebraMap R K (v j))
  have geometric_points (j : ι) :
      (V j) ^ 2 = (PK.map (algebraMap K Ωg)).eval (U j) := by
    have first := congrArg (algebraMap R K) (points j)
    have second := congrArg (algebraMap K Ωg) first
    simpa only [map_pow, ← eval₂_at_apply, ← eval_map] using second
  obtain ⟨F, finite, u', v', abscissae, ordinates, _point_relations, finite_principal⟩ :=
    finite_generic_affine_torsion_coordinates PK U V geometric_points 1
      (by simpa only [pow_one] using principal)
  have : FiniteDimensional K F := finite
  let : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let C := integralClosure R F
  obtain ⟨dvr, result⟩ := finite_extension_complete_order R K F
  have : IsDiscreteValuationRing C := dvr
  obtain ⟨fraction, _complete, finite_order⟩ := result
  have : IsFractionRing C F := fraction
  have : Module.Finite R C := finite_order
  have : Module.IsTorsionFree R F := Module.IsTorsionFree.trans_faithfulSMul R K F
  have : Module.IsTorsionFree R C := IsIntegralClosure.isTorsionFree R F
  have : FaithfulSMul R C := inferInstance
  let inc := algebraMap R C
  have : IsLocalHom inc := inferInstance
  let residue_map := IsLocalRing.ResidueField.map inc
  have : CharP (IsLocalRing.ResidueField C) 5 :=
    CharP.of_ringHom_of_ne_zero residue_map 5 (by decide)
  let PC := P.map inc
  have model_c : PC.map (IsLocalRing.residue C) = X ^ 5 - X := by
    have commute : (IsLocalRing.residue C).comp inc =
        residue_map.comp (IsLocalRing.residue R) :=
      (IsLocalRing.ResidueField.map_comp_residue inc).symm
    dsimp [PC]
    rw [Polynomial.map_map, commute, ← Polynomial.map_map, model]
    simp
  have generic_polynomial :
      PC.map (algebraMap C F) = PK.map (algebraMap K F) := by
    dsimp [PC, PK, inc]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro r
    change algebraMap C F (algebraMap R C r) = algebraMap K F (algebraMap R K r)
    rw [← IsScalarTower.algebraMap_apply R C F,
      ← IsScalarTower.algebraMap_apply R K F]
  have base_coordinates (r : R) :
      F.val (algebraMap C F (inc r)) =
        algebraMap K Ωg (algebraMap R K r) := by
    change F.val (algebraMap C F (algebraMap R C r)) = _
    rw [← IsScalarTower.algebraMap_apply R C F,
      IsScalarTower.algebraMap_apply R K F, F.val.commutes]
  have abscissa_coordinates (j : ι) : algebraMap C F (inc (u j)) = u' j := by
    apply F.val.injective
    exact (base_coordinates (u j)).trans (abscissae j).symm
  have ordinate_coordinates (j : ι) : algebraMap C F (inc (v j)) = v' j := by
    apply F.val.injective
    exact (base_coordinates (v j)).trans (ordinates j).symm
  have integral_points (j : ι) :
      (inc (v j)) ^ 2 = PC.eval (inc (u j)) := by
    simpa only [map_pow, ← eval₂_at_apply, ← eval_map] using congrArg inc (points j)
  have principal_c :
      (∏ j, pointIdeal (PC.map (algebraMap C F))
        (algebraMap C F (inc (u j))) (algebraMap C F (inc (v j)))).IsPrincipal := by
    simpa only [pow_one, generic_polynomial, abscissa_coordinates,
      ordinate_coordinates] using finite_principal
  have reduced := horizontal_point_power_reduction
    PC (monic.map inc) ((monic.natDegree_map inc).trans degree) model_c
    (fun j => inc (u j)) (fun j => inc (v j)) integral_points 1
    (by simpa only [pow_one] using principal_c)
  let embedding :
      IsLocalRing.ResidueField C →ₐ[IsLocalRing.ResidueField R] Ωc := IsAlgClosed.lift
  have target_polynomial :
      (PC.map (IsLocalRing.residue C)).map embedding.toRingHom =
        branchPolynomial (0 : Ωc) := by
    rw [model_c]
    simp [branchPolynomial]
  have target_coordinates (r : R) :
      embedding (IsLocalRing.residue C (inc r)) =
        algebraMap (IsLocalRing.ResidueField R) Ωc (IsLocalRing.residue R r) := by
    rw [← IsLocalRing.ResidueField.algebraMap_residue, embedding.commutes]
  have geometric := point_product_affine_power_basechange
    embedding.toRingHom (PC.map (IsLocalRing.residue C))
    (branchPolynomial (0 : Ωc)) target_polynomial
    (fun j => IsLocalRing.residue C (inc (u j)))
    (fun j => IsLocalRing.residue C (inc (v j))) 1 reduced
  simpa only [pow_one, target_coordinates] using geometric

#print axioms geometric_horizontal_principality_reduces

end
end BealCM.FiveFibre.GeometricOdd
