import FiveGeometricTorsionModule

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen LocalizedTorsion

/-- The three actual closed-fibre inertia identities transfer through
the injective geometric specialization to the constructed geometric
horizontal torsion module. -/
theorem geometric_torsion_operator_relations
    {R K Ωg Ωc : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Finite (IsLocalRing.ResidueField R)] [CharP (IsLocalRing.ResidueField R) 5]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field Ωg] [Algebra K Ωg] [Algebra.IsAlgebraic K Ωg] [IsAlgClosed Ωg]
    [Field Ωc] [Algebra (IsLocalRing.ResidueField R) Ωc] [IsAlgClosed Ωc] [CharP Ωc 5]
    [Algebra.IsAlgebraic (IsLocalRing.ResidueField R) Ωc]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    [IsDedekindDomain (doubleCover
      (P.map ((algebraMap K Ωg).comp (algebraMap R K))))]
    [IsDedekindDomain (doubleCover
      (P.map ((algebraMap (IsLocalRing.ResidueField R) Ωc).comp
        (IsLocalRing.residue R))))]
    (roots : Fin 5 → R) (factor : P = ∏ j : Fin 5, X - C (roots j))
    (p : ℕ) (order_unit : IsUnit (p : R)) (odd : Odd p)
    (i : Ωc) (square : i ^ 2 = -1)
    (wild tame : powerTorsion
      (geometricHorizontalClasses (K := K) (Ωg := Ωg) (Ωc := Ωc) P model) p →*
      powerTorsion
        (geometricHorizontalClasses (K := K) (Ωg := Ωg) (Ωc := Ωc) P model) p)
    (wild_equivariance : ∀ x,
      geometricTorsionSpecialization P monic degree model p (wild x) =
        torsionMap (classEquiv (conjugatedWildOpen Ωc)).toMonoidHom p
          (geometricTorsionSpecialization P monic degree model p x))
    (tame_equivariance : ∀ x,
      geometricTorsionSpecialization P monic degree model p (tame x) =
        torsionMap (classEquiv (conjugatedTameOpen Ωc i square)).toMonoidHom p
          (geometricTorsionSpecialization P monic degree model p x)) :
    let T := geometricTorsionLinearAction P model p wild
    let Q := geometricTorsionLinearAction P model p tame
    T ^ 4 + T ^ 3 + T ^ 2 + T + 1 = 0 ∧ T * Q * T = Q ∧ Q ^ 2 = -1 := by
  let T := geometricTorsionLinearAction P model p wild
  let Q := geometricTorsionLinearAction P model p tame
  let π := geometricTorsionLinearSpecialization
    (K := K) (Ωg := Ωg) (Ωc := Ωc) P model p monic degree
  let closedT := closedWildOperator Ωc p
  let closedQ := closedTameOperator Ωc p i square
  have injective : Function.Injective π :=
    geometric_torsion_linear_specialization_injective
      P model p monic degree roots factor order_unit odd
  have wild_commutes (x : geometricHorizontalTorsion
      (K := K) (Ωg := Ωg) (Ωc := Ωc) P model p) :
      π (T x) = closedT (π x) :=
    geometric_torsion_linear_intertwines P model p monic degree wild
      (conjugatedWildOpen Ωc) wild_equivariance x
  have tame_commutes (x : geometricHorizontalTorsion
      (K := K) (Ωg := Ωg) (Ωc := Ωc) P model p) :
      π (Q x) = closedQ (π x) :=
    geometric_torsion_linear_intertwines P model p monic degree tame
      (conjugatedTameOpen Ωc i square) tame_equivariance x
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    apply injective
    change π (T (T (T (T x))) + T (T (T x)) + T (T x) + T x + x) = π 0
    simp only [map_add, map_zero, wild_commutes]
    exact DFunLike.congr_fun (closed_wild_operator_norm Ωc p) (π x)
  · apply LinearMap.ext
    intro x
    apply injective
    change π (T (Q (T x))) = π (Q x)
    rw [wild_commutes, tame_commutes, wild_commutes, tame_commutes]
    exact DFunLike.congr_fun (closed_torsion_operator_reverse Ωc p i square) (π x)
  · apply LinearMap.ext
    intro x
    apply injective
    change π (Q (Q x)) = π (-x)
    rw [tame_commutes, tame_commutes, map_neg]
    exact DFunLike.congr_fun (closed_tame_operator_square Ωc p i square) (π x)

#print axioms geometric_torsion_operator_relations

end
end BealCM.FiveFibre.GeometricOdd
