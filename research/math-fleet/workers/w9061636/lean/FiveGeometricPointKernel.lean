import FivePointTorsionKernel
import FivePointProductBaseChange
import FiveCompleteClosedPrincipality

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen

/-- A geometrically trivial closed point product of odd torsion order
prime to five has geometrically trivial generic class. The necessary
finite residue coefficients and the complete coefficient extension are
constructed from the closed principal generator. -/
theorem geometric_point_product_torsion_kernel {B E Ω Ωc ι : Type*}
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [Finite (IsLocalRing.ResidueField B)]
    [CharP (IsLocalRing.ResidueField B) 5]
    [Field E] [CharZero E] [Algebra B E] [IsFractionRing B E]
    [Field Ω] [Algebra E Ω] [IsAlgClosed Ω]
    [Field Ωc] [Algebra (IsLocalRing.ResidueField B) Ωc]
    [IsAlgClosed Ωc] [Algebra.IsAlgebraic (IsLocalRing.ResidueField B) Ωc]
    [Fintype ι]
    (P : B[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue B) = X ^ 5 - X)
    (roots : Fin 5 → B) (factor : P = ∏ j : Fin 5, X - C (roots j))
    (u v : ι → B) (points : ∀ j, (v j) ^ 2 = P.eval (u j))
    (m : ℕ) (order_unit : IsUnit (m + 1 : B)) (odd : Odd (m + 1))
    (power :
      (((∏ j, pointIdeal (P.map (algebraMap B E))
        (algebraMap B E (u j)) (algebraMap B E (v j))).map
          (algebraMap (doubleCover (P.map (algebraMap B E)))
            (Localization.Away (ycoord (P.map (algebraMap B E)))))) ^ (m + 1)).IsPrincipal)
    (closed :
      ((∏ j, pointIdeal (branchPolynomial (0 : Ωc))
        (algebraMap (IsLocalRing.ResidueField B) Ωc (IsLocalRing.residue B (u j)))
        (algebraMap (IsLocalRing.ResidueField B) Ωc (IsLocalRing.residue B (v j)))).map
          (closedCurveMap Ωc)).IsPrincipal) :
    ((∏ j, pointIdeal ((P.map (algebraMap B E)).map (algebraMap E Ω))
      (algebraMap E Ω (algebraMap B E (u j)))
      (algebraMap E Ω (algebraMap B E (v j)))).map
        (algebraMap (doubleCover ((P.map (algebraMap B E)).map (algebraMap E Ω)))
          (Localization.Away (ycoord ((P.map (algebraMap B E)).map
            (algebraMap E Ω)))))).IsPrincipal := by
  classical
  obtain ⟨Q, qmonic, irreducible, result⟩ :=
    complete_closed_point_principality (E := E)
      (fun j => IsLocalRing.residue B (u j))
      (fun j => IsLocalRing.residue B (v j)) closed
  have : Fact (Irreducible (Q.map (algebraMap B E))) := ⟨irreducible⟩
  let L := AdjoinRoot (Q.map (algebraMap B E))
  let C := integralClosure B L
  obtain ⟨dvr, result⟩ := result
  have : IsDiscreteValuationRing C := dvr
  obtain ⟨faithful, finite_extension, fraction, complete, finite, closed_principal⟩ := result
  have : FaithfulSMul B C := faithful
  have : FiniteDimensional E L := finite_extension
  have : IsFractionRing C L := fraction
  have : IsAdicComplete (IsLocalRing.maximalIdeal C) C := complete
  have : Module.Finite B C := finite
  let inc := algebraMap B C
  have : IsLocalHom inc := inferInstance
  let residue_map := IsLocalRing.ResidueField.map inc
  have : CharP (IsLocalRing.ResidueField C) 5 :=
    CharP.of_ringHom_of_ne_zero residue_map 5 (by decide)
  let Pc := P.map inc
  let PL := Pc.map (algebraMap C L)
  let PE := P.map (algebraMap B E)
  let PΩ := PE.map (algebraMap E Ω)
  have model_c : Pc.map (IsLocalRing.residue C) = X ^ 5 - X := by
    have commute : (IsLocalRing.residue C).comp inc =
        residue_map.comp (IsLocalRing.residue B) :=
      (IsLocalRing.ResidueField.map_comp_residue inc).symm
    dsimp [Pc]
    rw [Polynomial.map_map, commute, ← Polynomial.map_map, model]
    simp
  have polynomial : PE.map (algebraMap E L) = PL := by
    dsimp [PE, PL, Pc, inc]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro b
    change algebraMap E L (algebraMap B E b) =
      algebraMap C L (algebraMap B C b)
    rw [← IsScalarTower.algebraMap_apply B E L,
      ← IsScalarTower.algebraMap_apply B C L]
  have coordinates (b : B) :
      algebraMap E L (algebraMap B E b) = algebraMap C L (inc b) := by
    rw [← IsScalarTower.algebraMap_apply B E L,
      ← IsScalarTower.algebraMap_apply B C L]
  have point_c (j : ι) : (inc (v j)) ^ 2 = Pc.eval (inc (u j)) := by
    simpa only [map_pow, ← eval₂_at_apply, ← eval_map] using congrArg inc (points j)
  have factor_c : Pc = ∏ j : Fin 5, X - Polynomial.C (inc (roots j)) := by
    simp only [Pc, factor, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  have power_c := point_product_ordinate_power_basechange
    (algebraMap E L) PE PL polynomial
    (fun j => algebraMap B E (u j)) (fun j => algebraMap B E (v j))
    (m + 1) power
  simp only [coordinates] at power_c
  have unit_c : IsUnit (m + 1 : C) := by
    simpa only [map_add, map_natCast, map_one] using order_unit.map inc
  have closed_c :
      ((∏ j, pointIdeal (branchPolynomial (0 : IsLocalRing.ResidueField C))
        (IsLocalRing.residue C (inc (u j)))
        (IsLocalRing.residue C (inc (v j)))).map
          (closedCurveMap (IsLocalRing.ResidueField C))).IsPrincipal := by
    simpa only [IsLocalRing.ResidueField.algebraMap_residue] using closed_principal
  have generic_principal := point_product_torsion_kernel
    (K := L) Pc (monic.map inc) ((monic.natDegree_map inc).trans degree)
    model_c (fun j => inc (roots j)) factor_c
    (fun j => inc (u j)) (fun j => inc (v j)) point_c m unit_c odd power_c
    (closed_point_product_canonical_principal (IsLocalRing.residue C) Pc model_c
      (fun j => inc (u j)) (fun j => inc (v j)) closed_c)
  let embedding : L →ₐ[E] Ω := IsAlgClosed.lift
  have target_polynomial : PL.map embedding.toRingHom = PΩ := by
    rw [← polynomial, Polynomial.map_map]
    change PE.map (embedding.toRingHom.comp (algebraMap E L)) = PE.map (algebraMap E Ω)
    congr 1
    apply RingHom.ext
    intro e
    exact embedding.commutes e
  have target_coordinates (b : B) :
      embedding (algebraMap C L (inc b)) = algebraMap E Ω (algebraMap B E b) := by
    rw [← coordinates, embedding.commutes]
  have geometric := point_product_ordinate_power_basechange
    embedding.toRingHom PL PΩ target_polynomial
    (fun j => algebraMap C L (inc (u j)))
    (fun j => algebraMap C L (inc (v j))) 1 (by simpa only [pow_one] using generic_principal)
  simpa only [pow_one, target_coordinates] using geometric

#print axioms geometric_point_product_torsion_kernel

end
end BealCM.FiveFibre.GeometricOdd
