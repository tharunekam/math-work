import FiveFiniteGoodPointSupport
import FivePrincipalScaling
import FiveOrdinateOpenBaseChange
import FiveGenericCommonOpenDedekind

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen

/-- Every finite generic torsion divisor has positive good horizontal
support in one actual finite complete coefficient order, preserving its
principal-power relation on the actual ordinate open. -/
theorem finite_generic_torsion_good_support {R K ι : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5] [Fintype ι]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (roots : Fin 5 → R) (factor : P = ∏ j : Fin 5, X - C (roots j))
    (x y : ι → K) (given_points : ∀ j, (y j) ^ 2 =
      (P.map (algebraMap R K)).eval (x j))
    (m : ℕ)
    (power :
      (((∏ j, pointIdeal (P.map (algebraMap R K)) (x j) (y j)).map
        (algebraMap (doubleCover (P.map (algebraMap R K)))
          (Localization.Away (ycoord (P.map (algebraMap R K)))))) ^ m).IsPrincipal) :
    ∃ Q : ι → R[X], (∀ j, (Q j).Monic) ∧
      let L := ((∏ j, Q j).map (algebraMap R K)).SplittingField
      letI : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
      let C := integralClosure R L
      let Pc := P.map (algebraMap R C)
      let f := algebraMap C L
      ∃ dvr : IsDiscreteValuationRing C, letI := dvr
        IsFractionRing C L ∧ IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧
        Module.Finite R C ∧
        ∃ (n : ℕ) (u v : Fin n → C) (a b : doubleCover (Pc.map f)),
          (∀ j, (v j) ^ 2 = Pc.eval (u j)) ∧
          (∀ j, IsUnit (v j)) ∧ a ≠ 0 ∧ b ≠ 0 ∧
          (∏ j : ι, pointIdeal (Pc.map f) (algebraMap K L (x j))
            (algebraMap K L (y j))) * Ideal.span {a} =
          (∏ j : Fin n, pointIdeal (Pc.map f) (f (u j)) (f (v j))) *
            Ideal.span {b} ∧
          (((∏ j : Fin n, pointIdeal (Pc.map f) (f (u j)) (f (v j))).map
            (algebraMap (doubleCover (Pc.map f))
              (Localization.Away (ycoord (Pc.map f))))) ^ m).IsPrincipal := by
  classical
  obtain ⟨Q, qmonic, dvr, fraction, complete, finite, n, u, v,
    a, b, points, units, an, bn, relation⟩ :=
    finite_generic_point_good_support P monic degree model x y given_points
  let L := ((∏ j, Q j).map (algebraMap R K)).SplittingField
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  let C := integralClosure R L
  let Pc := P.map (algebraMap R C)
  let f := algebraMap C L
  let PL := Pc.map f
  let PK := P.map (algebraMap R K)
  have : IsDiscreteValuationRing C := dvr
  have flat : PL = P.map (algebraMap R L) := by
    dsimp [PL, Pc, f]
    rw [Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro r
    exact (IsScalarTower.algebraMap_apply R C L r).symm
  have polynomial : PK.map (algebraMap K L) = PL := by
    dsimp [PK, PL, Pc, f]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro r
    change algebraMap K L (algebraMap R K r) =
      algebraMap C L (algebraMap R C r)
    rw [← IsScalarTower.algebraMap_apply R K L,
      ← IsScalarTower.algebraMap_apply R C L]
  have coefficient_injective : Function.Injective (algebraMap R L) :=
    (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have dedekind := branch_dedekind_from_reduction (IsLocalRing.residue R)
    (algebraMap R L) coefficient_injective roots (by rw [← factor]; exact model)
  rw [← factor, ← flat] at dedekind
  have : IsDedekindDomain (doubleCover PL) := dedekind
  have : IsDedekindDomain (Localization.Away (ycoord PL)) := ordinate_open_dedekind PL
  let I₀ := ∏ j, pointIdeal PK (x j) (y j)
  let I := ∏ j, pointIdeal PL (algebraMap K L (x j)) (algebraMap K L (y j))
  let J := ∏ j : Fin n, pointIdeal PL (f (u j)) (f (v j))
  have mapped : I₀.map (doubleCoverMap (algebraMap K L) PK PL polynomial) = I := by
    change (Ideal.mapHom (doubleCoverMap (algebraMap K L) PK PL polynomial))
      (∏ j, pointIdeal PK (x j) (y j)) = I
    rw [map_prod]
    exact Finset.prod_congr rfl (fun j _ =>
      point_ideal_basechange (algebraMap K L) PK PL polynomial (x j) (y j))
  have source_power := ordinate_open_power_basechange (algebraMap K L)
    PK PL polynomial I₀ m power
  rw [mapped] at source_power
  have I_nonzero : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr
    (fun j _ => point_ideal_nonzero PL _ _)
  have J_nonzero : J ≠ ⊥ := Finset.prod_ne_zero_iff.mpr
    (fun j _ => point_ideal_nonzero PL _ _)
  refine ⟨Q, qmonic, dvr, fraction, complete, finite,
    n, u, v, a, b, points, units, an, bn, relation, ?_⟩
  exact mapped_power_of_principal_scaling
    (algebraMap (doubleCover PL) (Localization.Away (ycoord PL)))
    (ordinate_open_map_injective PL) I J I_nonzero J_nonzero
    a b an bn relation m source_power

#print axioms finite_generic_torsion_good_support

end
end BealCM.FiveFibre.GeometricOdd
