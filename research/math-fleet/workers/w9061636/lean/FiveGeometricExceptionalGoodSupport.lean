import FiveFiniteExceptionalPoint
import FiveNonintegralGoodSupport
import FivePointProductBaseChange

open Polynomial
open scoped BigOperators

namespace BealCM.FiveFibre.GeometricOdd

open IntegralTower Normalization ProjectiveCorrespondence BealCM.RealCorrespondence
noncomputable section

/-- Every geometric exceptional boundary point has an actual finite
good horizontal representative whose reduced ordinate-open ideal is
principal. The displayed generic principal scaling retains the original
geometric point under a specified extension-field embedding. -/
theorem geometric_exceptional_good_support
    {R K Ω : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
    (P : R[X]) (monic : P.Monic) (degree : P.natDegree = 5)
    (model : P.map (IsLocalRing.residue R) = X ^ 5 - X)
    (k rho e fiveFactor uniformizer scale center : R)
    (five : (5 : R) = uniformizer ^ 8 * fiveFactor)
    (uniformizer_nonzero : uniformizer ≠ 0) (five_factor_nonzero : fiveFactor ≠ 0)
    (parameter_nonzero : k ≠ 0)
    (uniformizer_residue : IsLocalRing.residue R uniformizer = 0)
    (real_root : IsLocalRing.residue R rho = 2)
    (scale_unit : IsLocalRing.residue R scale ≠ 0)
    (center_unit : IsLocalRing.residue R center ≠ 0)
    (x y z : Ω)
    (point : y ^ 2 =
      ((P.map (algebraMap R K)).map (algebraMap K Ω)).eval x)
    (finite : z - algebraMap K Ω (algebraMap R K (125 * k ^ 2 * e)) ≠ 0)
    (relation : correspondence
      (algebraMap K Ω (algebraMap R K (5 * k)))
      (algebraMap K Ω (algebraMap R K (uniformizer ^ 4 * rho)))
      (algebraMap K Ω (algebraMap R K (125 * k ^ 2 * e))) 0 z = 0)
    (coordinate : x =
      algebraMap K Ω (algebraMap R K scale) /
        (algebraMap K Ω (algebraMap R K uniformizer)) ^ 2 +
      (algebraMap K Ω (algebraMap R K scale) *
          (algebraMap K Ω (algebraMap R K (125 * k ^ 2 * e)) -
            algebraMap K Ω (algebraMap R K center)) /
          (algebraMap K Ω (algebraMap R K uniformizer)) ^ 2) /
        (z - algebraMap K Ω (algebraMap R K (125 * k ^ 2 * e)))) :
    let PΩ := (P.map (algebraMap R K)).map (algebraMap K Ω)
    ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧
      letI : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
      let B := integralClosure R F
      ∃ Q : Fin 5 → B[X], (∀ j, (Q j).Monic ∧ (Q j).natDegree = 4) ∧
        let L := ((Finset.univ.prod Q).map (algebraMap B F)).SplittingField
        letI : Algebra B L := ((algebraMap F L).comp (algebraMap B F)).toAlgebra
        letI : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
        let C := integralClosure B L
        letI : Algebra R C := ((algebraMap B C).comp (algebraMap R B)).toAlgebra
        let PC := P.map (algebraMap R C)
        ∃ dvr : IsDiscreteValuationRing C, letI := dvr
          IsFractionRing C L ∧ IsAdicComplete (IsLocalRing.maximalIdeal C) C ∧
          Module.Finite R C ∧ FiniteDimensional K L ∧
          ∃ embedding : L →ₐ[K] Ω,
            (PC.map (algebraMap C L)).map embedding.toRingHom = PΩ ∧
            ∃ (u v : Fin 5 → Fin 4 → C) (a b : doubleCover PΩ),
              (∀ j l, (v j l) ^ 2 = PC.eval (u j l)) ∧
              (∀ j l, IsUnit (v j l)) ∧ a ≠ 0 ∧ b ≠ 0 ∧
              pointIdeal PΩ x y * Ideal.span {a} =
                (Finset.univ.prod (fun j : Fin 5 =>
                  Finset.univ.prod (fun l : Fin 4 =>
                    pointIdeal PΩ (embedding (algebraMap C L (u j l)))
                      (embedding (algebraMap C L (v j l)))))) * Ideal.span {b} ∧
              ∀ (S : Type*) [CommRing S]
                (g : doubleCover (PC.map (IsLocalRing.residue C)) →+* S),
                IsUnit (g (ycoord (PC.map (IsLocalRing.residue C)))) →
                ((Finset.univ.prod (fun j : Fin 5 =>
                  Finset.univ.prod (fun l : Fin 4 =>
                    pointIdeal (PC.map (IsLocalRing.residue C))
                      (IsLocalRing.residue C (u j l))
                      (IsLocalRing.residue C (v j l))))).map g).IsPrincipal := by
  classical
  let PK := P.map (algebraMap R K)
  let PΩ := PK.map (algebraMap K Ω)
  obtain ⟨F, finiteF, dvrB, fractionB, completeB, finiteB,
    x0, y0, z0, imageX, imageY, _imageZ, pointB, outside⟩ :=
      finite_exceptional_point P k rho e fiveFactor uniformizer scale center five
        uniformizer_nonzero five_factor_nonzero parameter_nonzero
        uniformizer_residue real_root scale_unit center_unit
        x y z point finite relation coordinate
  have : FiniteDimensional K F := finiteF
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := integralClosure R F
  have : IsDiscreteValuationRing B := dvrB
  have : IsFractionRing B F := fractionB
  have : IsAdicComplete (IsLocalRing.maximalIdeal B) B := completeB
  have : Module.Finite R B := finiteB
  have : Module.IsTorsionFree R F := Module.IsTorsionFree.trans_faithfulSMul R K F
  have : Module.IsTorsionFree R B := IsIntegralClosure.isTorsionFree R F
  let inc := algebraMap R B
  let PB := P.map inc
  have : IsLocalHom inc := inferInstance
  let residue_map := IsLocalRing.ResidueField.map inc
  have : CharP (IsLocalRing.ResidueField B) 5 :=
    CharP.of_ringHom_of_ne_zero residue_map 5 (by decide)
  have modelB : PB.map (IsLocalRing.residue B) = X ^ 5 - X := by
    have commute : (IsLocalRing.residue B).comp inc =
        residue_map.comp (IsLocalRing.residue R) :=
      (IsLocalRing.ResidueField.map_comp_residue inc).symm
    dsimp [PB]
    rw [Polynomial.map_map, commute, ← Polynomial.map_map, model]
    simp
  obtain ⟨Q, quartics, dvr, fraction, complete, finiteC, u, v, a, b,
    goodPoints, goodUnits, aNonzero, bNonzero, scaling, closed⟩ :=
      nonintegral_point_good_support_with_open_reduction
        PB (monic.map inc) ((monic.natDegree_map inc).trans degree)
        modelB x0 y0 pointB outside
  let L := ((Finset.univ.prod Q).map (algebraMap B F)).SplittingField
  let : Algebra B L := ((algebraMap F L).comp (algebraMap B F)).toAlgebra
  have : IsScalarTower B F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let C := integralClosure B L
  let : Algebra R C := ((algebraMap B C).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let PC := P.map (algebraMap R C)
  let PL := (PB.map (algebraMap B C)).map (algebraMap C L)
  have : IsDiscreteValuationRing C := dvr
  have : IsFractionRing C L := fraction
  have : Module.Finite B C := finiteC
  have : Module.Finite R C := Module.Finite.trans B C
  have : FiniteDimensional K L := Module.Finite.trans F L
  let overF : L →ₐ[F] Ω := IsAlgClosed.lift
  let embedding : L →ₐ[K] Ω := overF.restrictScalars K
  have polynomialF : PB.map (algebraMap B F) = PK.map (algebraMap K F) := by
    dsimp [PB, PK, inc]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro r
    change algebraMap B F (algebraMap R B r) = algebraMap K F (algebraMap R K r)
    rw [← IsScalarTower.algebraMap_apply R B F, ← IsScalarTower.algebraMap_apply R K F]
  have polynomialL : (PK.map (algebraMap K F)).map (algebraMap F L) = PL := by
    rw [← polynomialF]
    dsimp [PL]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro r
    change algebraMap F L (algebraMap B F r) = algebraMap C L (algebraMap B C r)
    rw [← IsScalarTower.algebraMap_apply B F L, ← IsScalarTower.algebraMap_apply B C L]
  have targetPolynomial : PL.map embedding.toRingHom = PΩ := by
    rw [← polynomialL, Polynomial.map_map, Polynomial.map_map]
    change PK.map (embedding.toRingHom.comp (algebraMap K L)) = PK.map (algebraMap K Ω)
    congr 1
    apply RingHom.ext
    exact embedding.commutes
  have integralPolynomial : PB.map (algebraMap B C) = PC := by
    dsimp [PB, PC, inc]
    rw [Polynomial.map_map]
    rfl
  have originalX : embedding (algebraMap F L x0) = x := by
    change overF (algebraMap F L x0) = x
    rw [overF.commutes]
    exact imageX
  have originalY : embedding (algebraMap F L y0) = y := by
    change overF (algebraMap F L y0) = y
    rw [overF.commutes]
    exact imageY
  let changeCoefficients := doubleCoverMap embedding.toRingHom PL PΩ targetPolynomial
  have injective : Function.Injective changeCoefficients :=
    double_cover_map_injective embedding.toRingHom embedding.injective PL PΩ targetPolynomial
  have mappedProduct :
      (Finset.univ.prod (fun j : Fin 5 =>
        Finset.univ.prod (fun l : Fin 4 =>
          pointIdeal PL (algebraMap C L (u j l)) (algebraMap C L (v j l))))).map
          changeCoefficients =
        Finset.univ.prod (fun j : Fin 5 =>
          Finset.univ.prod (fun l : Fin 4 =>
            pointIdeal PΩ (embedding (algebraMap C L (u j l)))
              (embedding (algebraMap C L (v j l))))) := by
    change (Ideal.mapHom changeCoefficients)
      (Finset.univ.prod (fun j : Fin 5 =>
        Finset.univ.prod (fun l : Fin 4 =>
          pointIdeal PL (algebraMap C L (u j l)) (algebraMap C L (v j l))))) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    exact point_product_basechange embedding.toRingHom PL PΩ targetPolynomial
      (fun l : Fin 4 => algebraMap C L (u j l))
      (fun l : Fin 4 => algebraMap C L (v j l))
  have mappedScaling :
      pointIdeal PΩ x y * Ideal.span {changeCoefficients a} =
        (Finset.univ.prod (fun j : Fin 5 =>
          Finset.univ.prod (fun l : Fin 4 =>
            pointIdeal PΩ (embedding (algebraMap C L (u j l)))
              (embedding (algebraMap C L (v j l)))))) *
          Ideal.span {changeCoefficients b} := by
    have mapped := congrArg (Ideal.map changeCoefficients) scaling
    simpa only [Ideal.map_mul, Ideal.map_span, Set.image_singleton,
      point_ideal_basechange, mappedProduct, originalX, originalY] using mapped
  refine ⟨F, finiteF, Q, quartics, dvr, fraction, complete,
    inferInstance, inferInstance, embedding, ?_, u, v,
    changeCoefficients a, changeCoefficients b, ?_, goodUnits, ?_, ?_,
    mappedScaling, ?_⟩
  · simpa only [PL, integralPolynomial] using targetPolynomial
  · simpa only [integralPolynomial] using goodPoints
  · intro zero
    exact aNonzero (injective (by simpa only [map_zero] using zero))
  · intro zero
    exact bNonzero (injective (by simpa only [map_zero] using zero))
  · simpa only [integralPolynomial] using closed

#print axioms geometric_exceptional_good_support

end
end BealCM.FiveFibre.GeometricOdd
