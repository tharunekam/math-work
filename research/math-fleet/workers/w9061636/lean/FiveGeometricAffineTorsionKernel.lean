import FiveGeometricPrincipalReduction
import FiveGeometricPointKernel
import FiveOpenHorizontalSpecialization

open Polynomial
open scoped BigOperators

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen OddPole

/-- Odd geometric affine torsion of order invertible on the complete
coefficient ring specializes injectively on actual horizontal point
products. The finite extension carrying the torsion generator is
constructed from that generator's finite coefficient support. -/
theorem geometric_horizontal_torsion_kernel {R K Ωg Ωc ι : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Finite (IsLocalRing.ResidueField R)]
    [CharP (IsLocalRing.ResidueField R) 5]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field Ωg] [Algebra K Ωg] [Algebra.IsAlgebraic K Ωg] [IsAlgClosed Ωg]
    [Field Ωc] [Algebra (IsLocalRing.ResidueField R) Ωc] [IsAlgClosed Ωc]
    [Algebra.IsAlgebraic (IsLocalRing.ResidueField R) Ωc] [Fintype ι]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (roots : Fin 5 → R) (factor : P = ∏ j : Fin 5, X - C (roots j))
    (u v : ι → R) (points : ∀ j, (v j) ^ 2 = P.eval (u j))
    (p : ℕ) (order_unit : IsUnit (p : R)) (odd : Odd p)
    (power :
      ((∏ j, pointIdeal ((P.map (algebraMap R K)).map (algebraMap K Ωg))
        (algebraMap K Ωg (algebraMap R K (u j)))
        (algebraMap K Ωg (algebraMap R K (v j)))) ^ p).IsPrincipal)
    (closed :
      (∏ j, pointIdeal (branchPolynomial (0 : Ωc))
        (algebraMap (IsLocalRing.ResidueField R) Ωc (IsLocalRing.residue R (u j)))
        (algebraMap (IsLocalRing.ResidueField R) Ωc (IsLocalRing.residue R (v j)))).IsPrincipal) :
    (∏ j, pointIdeal ((P.map (algebraMap R K)).map (algebraMap K Ωg))
      (algebraMap K Ωg (algebraMap R K (u j)))
      (algebraMap K Ωg (algebraMap R K (v j)))).IsPrincipal := by
  let PK := P.map (algebraMap R K)
  let U : ι → Ωg := fun j => algebraMap K Ωg (algebraMap R K (u j))
  let V : ι → Ωg := fun j => algebraMap K Ωg (algebraMap R K (v j))
  have geometric_points (j : ι) :
      (V j) ^ 2 = (PK.map (algebraMap K Ωg)).eval (U j) := by
    have first := congrArg (algebraMap R K) (points j)
    have second := congrArg (algebraMap K Ωg) first
    simpa only [map_pow, ← eval₂_at_apply, ← eval_map] using second
  obtain ⟨F, finite, u', v', abscissae, ordinates, _point_relations, finite_principal⟩ :=
    finite_generic_affine_torsion_coordinates PK U V geometric_points p power
  have : FiniteDimensional K F := finite
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let C := integralClosure R F
  obtain ⟨dvr, result⟩ := finite_extension_complete_order R K F
  have : IsDiscreteValuationRing C := dvr
  obtain ⟨fraction, complete, finite_order⟩ := result
  have : IsFractionRing C F := fraction
  have : IsAdicComplete (IsLocalRing.maximalIdeal C) C := complete
  have : Module.Finite R C := finite_order
  have : Module.IsTorsionFree R F := Module.IsTorsionFree.trans_faithfulSMul R K F
  have : Module.IsTorsionFree R C := IsIntegralClosure.isTorsionFree R F
  have : FaithfulSMul R C := inferInstance
  let inc := algebraMap R C
  have : IsLocalHom inc := inferInstance
  let residue_map := IsLocalRing.ResidueField.map inc
  have : CharP (IsLocalRing.ResidueField C) 5 :=
    CharP.of_ringHom_of_ne_zero residue_map 5 (by decide)
  have : Finite (IsLocalRing.ResidueField C) :=
    IsLocalRing.ResidueField.finite_of_finite (R := R) (S := C) inferInstance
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
  let J := ∏ j, pointIdeal (PC.map (algebraMap C F))
    (algebraMap C F (inc (u j))) (algebraMap C F (inc (v j)))
  have power_c : (J ^ p).IsPrincipal := by
    simpa only [J, generic_polynomial, abscissa_coordinates,
      ordinate_coordinates] using finite_principal
  have : (J ^ p).IsPrincipal := power_c
  have mapped_power :
      ((J ^ p).map (algebraMap (doubleCover (PC.map (algebraMap C F)))
        (Localization.Away (ycoord (PC.map (algebraMap C F)))))).IsPrincipal :=
    inferInstance
  have localized_power :
      ((J.map (algebraMap (doubleCover (PC.map (algebraMap C F)))
        (Localization.Away (ycoord (PC.map (algebraMap C F)))))) ^ p).IsPrincipal := by
    simpa only [Ideal.map_pow] using mapped_power
  let embedding :
      IsLocalRing.ResidueField C →ₐ[IsLocalRing.ResidueField R] Ωc := IsAlgClosed.lift
  let : Algebra (IsLocalRing.ResidueField C) Ωc := embedding.toRingHom.toAlgebra
  have : IsScalarTower (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField C) Ωc :=
    IsScalarTower.of_algebraMap_eq (fun x => (embedding.commutes x).symm)
  have : Algebra.IsAlgebraic (IsLocalRing.ResidueField C) Ωc :=
    Algebra.IsAlgebraic.tower_top (K := IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField C)
  have closed_coordinates (r : R) :
      algebraMap (IsLocalRing.ResidueField C) Ωc (IsLocalRing.residue C (inc r)) =
        algebraMap (IsLocalRing.ResidueField R) Ωc (IsLocalRing.residue R r) := by
    change embedding (IsLocalRing.residue C (inc r)) = _
    rw [← IsLocalRing.ResidueField.algebraMap_residue, embedding.commutes]
  have closed_c :
      ((∏ j, pointIdeal (branchPolynomial (0 : Ωc))
        (algebraMap (IsLocalRing.ResidueField C) Ωc (IsLocalRing.residue C (inc (u j))))
        (algebraMap (IsLocalRing.ResidueField C) Ωc (IsLocalRing.residue C (inc (v j))))).map
          (closedCurveMap Ωc)).IsPrincipal := by
    have : (∏ j, pointIdeal (branchPolynomial (0 : Ωc))
        (algebraMap (IsLocalRing.ResidueField C) Ωc (IsLocalRing.residue C (inc (u j))))
        (algebraMap (IsLocalRing.ResidueField C) Ωc (IsLocalRing.residue C (inc (v j))))).IsPrincipal := by
      simpa only [closed_coordinates] using closed
    infer_instance
  have factor_c : PC = ∏ j : Fin 5, X - Polynomial.C (inc (roots j)) := by
    simp only [PC, factor, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  have unit_c : IsUnit (p : C) := by
    simpa only [map_natCast] using order_unit.map inc
  have positive : 0 < p := by
    obtain ⟨n, equation⟩ := odd
    omega
  have exponent : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  have geometric_open := geometric_point_product_torsion_kernel
    (B := C) (E := F) (Ω := Ωg) (Ωc := Ωc)
    PC (monic.map inc) ((monic.natDegree_map inc).trans degree) model_c
    (fun j => inc (roots j)) factor_c
    (fun j => inc (u j)) (fun j => inc (v j)) integral_points (p - 1)
    (by simpa only [exponent] using unit_c)
    (by simpa only [exponent] using odd)
    (by simpa only [exponent] using localized_power) closed_c
  let PΩ := PK.map (algebraMap K Ωg)
  have target_polynomial :
      (PC.map (algebraMap C F)).map (algebraMap F Ωg) = PΩ := by
    rw [generic_polynomial, Polynomial.map_map]
    change PK.map ((algebraMap F Ωg).comp (algebraMap K F)) = PK.map (algebraMap K Ωg)
    congr 1
    apply RingHom.ext
    intro k
    exact F.val.commutes k
  have target_coordinates (r : R) :
      algebraMap F Ωg (algebraMap C F (inc r)) =
        algebraMap K Ωg (algebraMap R K r) := base_coordinates r
  let I := ∏ j, pointIdeal PΩ (U j) (V j)
  have localized :
      (I.map (algebraMap (doubleCover PΩ)
        (Localization.Away (ycoord PΩ)))).IsPrincipal := by
    simpa only [target_polynomial, target_coordinates] using geometric_open
  let generic := (algebraMap K Ωg).comp (algebraMap R K)
  have injective : Function.Injective generic :=
    (algebraMap K Ωg).injective.comp (IsFractionRing.injective R K)
  have reduced_factor :
      (∏ j : Fin 5, X - Polynomial.C (roots j)).map (IsLocalRing.residue R) =
        X ^ 5 - X := by
    rw [← factor]
    exact model
  have distinct := branch_distinct_from_reduction (IsLocalRing.residue R)
    generic injective roots reduced_factor
  have generic_factor : PΩ = ∏ j : Fin 5, X - Polynomial.C (generic (roots j)) := by
    simp only [PΩ, PK, factor, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  have : IsDedekindDomain (doubleCover PΩ) := by
    have result := branch_dedekind_from_reduction (IsLocalRing.residue R)
      generic injective roots reduced_factor
    dsimp [PΩ, PK]
    rw [Polynomial.map_map]
    simpa only [← factor] using result
  have : IsDedekindDomain (Localization.Away (ycoord PΩ)) := ordinate_open_dedekind PΩ
  have : Module.IsTorsionFree (doubleCover PΩ) (Localization.Away (ycoord PΩ)) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (ordinate_open_map_injective PΩ)
  have : CharZero Ωg := charZero_of_injective_algebraMap (algebraMap K Ωg).injective
  have two : (2 : Ωg) ≠ 0 := by norm_num
  have nonzero : I ≠ ⊥ :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => point_ideal_nonzero PΩ _ _)
  exact split_odd_ideal_principal_of_localized_principal
    (S := Localization.Away (ycoord PΩ)) PΩ two
    (fun j => generic (roots j)) distinct generic_factor p odd I nonzero power localized

#print axioms geometric_horizontal_torsion_kernel

end
end BealCM.FiveFibre.GeometricOdd
