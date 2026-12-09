import FiveFinitePointwiseGoodSupport
import FiveCombineGoodSupport
import FivePrincipalScaling
import FivePointProductBaseChange
import FiveGenericCommonOpenDedekind

open Polynomial
open scoped BigOperators

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower CommonOpen

/-- A finite collection of affine torsion divisors has individual good
representatives over one common actual complete coefficient order.
Every original principal-power relation is preserved separately. -/
theorem finite_affine_torsion_good_families {R K ν : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5]
    [Fintype ν] (ι : ν → Type*) [∀ j, Fintype (ι j)]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (roots : Fin 5 → R) (factor : P = ∏ j : Fin 5, X - C (roots j))
    (x y : ∀ j, ι j → K)
    (points : ∀ j i, (y j i) ^ 2 = (P.map (algebraMap R K)).eval (x j i))
    (exponent : ν → ℕ)
    (power : ∀ j,
      ((∏ i, pointIdeal (P.map (algebraMap R K)) (x j i) (y j i)) ^
        exponent j).IsPrincipal) :
    ∃ Q : Sigma ι → R[X], (∀ z, (Q z).Monic) ∧
      let L := ((∏ z, Q z).map (algebraMap R K)).SplittingField
      letI : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
      let C := integralClosure R L
      let PC := P.map (algebraMap R C)
      let f := algebraMap C L
      ∃ dvr : IsDiscreteValuationRing C, letI := dvr
        IsFractionRing C L ∧ IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧
        Module.Finite R C ∧
        ∀ j, ∃ family : GoodPointFamily PC, ∃ a b : doubleCover (PC.map f),
          a ≠ 0 ∧ b ≠ 0 ∧
          (∏ i, pointIdeal (PC.map f) (algebraMap K L (x j i))
            (algebraMap K L (y j i))) * Ideal.span {a} =
          (∏ i, pointIdeal (PC.map f) (f (family.abscissae i))
            (f (family.ordinates i))) * Ideal.span {b} ∧
          ((∏ i, pointIdeal (PC.map f) (f (family.abscissae i))
            (f (family.ordinates i))) ^ exponent j).IsPrincipal := by
  classical
  let all_abscissae : Sigma ι → K := fun z => x z.1 z.2
  let all_ordinates : Sigma ι → K := fun z => y z.1 z.2
  have all_points (z : Sigma ι) :
      (all_ordinates z) ^ 2 = (P.map (algebraMap R K)).eval (all_abscissae z) := points z.1 z.2
  obtain ⟨Q, qmonic, dvr, fraction, complete, finite, point_support⟩ :=
    finite_generic_pointwise_good_support P monic degree model all_abscissae all_ordinates all_points
  let L := ((∏ z, Q z).map (algebraMap R K)).SplittingField
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  let C := integralClosure R L
  let PC := P.map (algebraMap R C)
  let f := algebraMap C L
  let PL := PC.map f
  let PK := P.map (algebraMap R K)
  have : IsDiscreteValuationRing C := dvr
  have flat : PL = P.map (algebraMap R L) := by
    dsimp [PL, PC, f]
    rw [Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro r
    exact (IsScalarTower.algebraMap_apply R C L r).symm
  have polynomial : PK.map (algebraMap K L) = PL := by
    dsimp [PK, PL, PC, f]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro r
    change algebraMap K L (algebraMap R K r) = algebraMap C L (algebraMap R C r)
    rw [← IsScalarTower.algebraMap_apply R K L,
      ← IsScalarTower.algebraMap_apply R C L]
  have coefficient_injective : Function.Injective (algebraMap R L) :=
    (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have dedekind := branch_dedekind_from_reduction (IsLocalRing.residue R)
    (algebraMap R L) coefficient_injective roots (by rw [← factor]; exact model)
  rw [← factor, ← flat] at dedekind
  have : IsDedekindDomain (doubleCover PL) := dedekind
  refine ⟨Q, qmonic, dvr, fraction, complete, finite, ?_⟩
  intro j
  obtain ⟨n, u, v, a, b, good_points, good_units,
    a_nonzero, b_nonzero, relation⟩ := combine_good_point_support PC f
      (fun i => algebraMap K L (x j i)) (fun i => algebraMap K L (y j i))
      (fun i => point_support ⟨j, i⟩)
  let family : GoodPointFamily PC :=
    { count := n
      abscissae := u
      ordinates := v
      onCurve := good_points
      ordinateUnit := good_units }
  let I := ∏ i, pointIdeal PL (algebraMap K L (x j i)) (algebraMap K L (y j i))
  let J := ∏ i : Fin n, pointIdeal PL (f (u i)) (f (v i))
  have source_power := point_product_affine_power_basechange (algebraMap K L)
    PK PL polynomial (x j) (y j) (exponent j) (power j)
  have I_nonzero : I ≠ ⊥ :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => point_ideal_nonzero PL _ _)
  have J_nonzero : J ≠ ⊥ :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => point_ideal_nonzero PL _ _)
  exact ⟨family, a, b, a_nonzero, b_nonzero, relation,
    principal_power_of_principal_scaling I J I_nonzero J_nonzero
      a b a_nonzero b_nonzero relation (exponent j) source_power⟩

#print axioms finite_affine_torsion_good_families

end
end BealCM.FiveFibre.GeometricOdd
