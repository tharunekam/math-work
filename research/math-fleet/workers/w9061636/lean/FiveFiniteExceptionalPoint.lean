import FiveFiniteGenericCoordinates
import FiveFiniteExtensionComplete
import FiveBoundaryFixedChart

open Polynomial

namespace BealCM.FiveFibre.GeometricOdd

open IntegralTower Normalization ProjectiveCorrespondence BealCM.RealCorrespondence
noncomputable section

/-- An actual geometric exceptional-fibre point descends to a finite
complete coefficient order where its fixed-chart abscissa is still
nonintegral. The original point and exceptional second coordinate are
all retained by the chosen intermediate-field inclusion. -/
theorem finite_exceptional_point
    {R K Ω : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) 5]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (P : R[X]) (k rho e fiveFactor uniformizer scale center : R)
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
    ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧
      letI : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
      let B := integralClosure R F
      ∃ dvr : IsDiscreteValuationRing B, letI := dvr
        IsFractionRing B F ∧ IsAdicComplete (IsLocalRing.maximalIdeal B) B ∧
        Module.Finite R B ∧
        ∃ x0 y0 z0 : F,
          (x0 : Ω) = x ∧ (y0 : Ω) = y ∧ (z0 : Ω) = z ∧
          y0 ^ 2 = ((P.map (algebraMap R B)).map (algebraMap B F)).eval x0 ∧
          ¬ IsLocalization.IsInteger B x0 := by
  classical
  let PK := P.map (algebraMap R K)
  let global : R →+* Ω := (algebraMap K Ω).comp (algebraMap R K)
  obtain ⟨F, finiteF, xs, ys, imageX, imageY, finitePoints, captured⟩ :=
    finite_generic_point_coordinates PK (fun _ : Unit => x) (fun _ : Unit => y)
      (fun _ => point) {z}
  have : FiniteDimensional K F := finiteF
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := integralClosure R F
  obtain ⟨dvr, fraction, complete, finiteB⟩ := finite_extension_complete_order R K F
  have : IsDiscreteValuationRing B := dvr
  have : IsFractionRing B F := fraction
  have : Module.Finite R B := finiteB
  have : Module.IsTorsionFree R F := Module.IsTorsionFree.trans_faithfulSMul R K F
  have : Module.IsTorsionFree R B := IsIntegralClosure.isTorsionFree R F
  let inc := algebraMap R B
  let f := algebraMap B F
  let g := (algebraMap K F).comp (algebraMap R K)
  have : IsLocalHom inc := inferInstance
  let residue_map := IsLocalRing.ResidueField.map inc
  have : CharP (IsLocalRing.ResidueField B) 5 :=
    CharP.of_ringHom_of_ne_zero residue_map 5 (by decide)
  have incInjective : Function.Injective inc := FaithfulSMul.algebraMap_injective R B
  have coefficientSquare (a : R) : f (inc a) = g a := by
    change algebraMap B F (algebraMap R B a) = algebraMap K F (algebraMap R K a)
    rw [← IsScalarTower.algebraMap_apply R B F, ← IsScalarTower.algebraMap_apply R K F]
  have globalCoefficient (a : R) : F.val (g a) = global a :=
    F.val.commutes (algebraMap R K a)
  obtain ⟨z0, imageZ⟩ := captured z (Finset.mem_singleton_self z)
  let x0 := xs ()
  let y0 := ys ()
  have firstImage : F.val x0 = x := imageX ()
  have secondImage : F.val y0 = y := imageY ()
  have finiteZ : z0 - g (125 * k ^ 2 * e) ≠ 0 := by
    intro zero
    apply finite
    simpa only [map_sub, globalCoefficient, imageZ, map_zero] using congrArg F.val zero
  have relationF :
      correspondence (g (5 * k)) (g (uniformizer ^ 4 * rho))
        (g (125 * k ^ 2 * e)) 0 z0 = 0 := by
    apply F.val.injective
    simpa [correspondence, map_ofNat, globalCoefficient, imageZ, global] using relation
  have coordinateF : x0 =
      g scale / (g uniformizer) ^ 2 +
        (g scale * (g (125 * k ^ 2 * e) - g center) / (g uniformizer) ^ 2) /
          (z0 - g (125 * k ^ 2 * e)) := by
    apply F.val.injective
    simpa only [map_add, map_mul, map_div₀, map_pow, map_sub,
      globalCoefficient, firstImage, imageZ] using coordinate
  have residueSquare (a : R) :
      IsLocalRing.residue B (inc a) = residue_map (IsLocalRing.residue R a) := by
    exact (RingHom.congr_fun (IsLocalRing.ResidueField.map_comp_residue inc) a).symm
  have fiveB : (5 : B) = (inc uniformizer) ^ 8 * inc fiveFactor := by
    simpa only [map_ofNat, map_mul, map_pow] using congrArg inc five
  have uniformizerB : IsLocalRing.residue B (inc uniformizer) = 0 := by
    rw [residueSquare, uniformizer_residue, map_zero]
  have realB : IsLocalRing.residue B (inc rho) = 2 := by
    rw [residueSquare, real_root, map_ofNat]
  have scaleB : IsLocalRing.residue B (inc scale) ≠ 0 := by
    rw [residueSquare]
    simpa only [map_zero] using residue_map.injective.ne scale_unit
  have centerB : IsLocalRing.residue B (inc center) ≠ 0 := by
    rw [residueSquare]
    simpa only [map_zero] using residue_map.injective.ne center_unit
  have exceptionalSquare :
      f (125 * inc k ^ 2 * inc e) = g (125 * k ^ 2 * e) := by
    simpa only [map_mul, map_pow, map_ofNat] using
      coefficientSquare (125 * k ^ 2 * e)
  have finiteBPoint : z0 - f (125 * inc k ^ 2 * inc e) ≠ 0 := by
    rw [exceptionalSquare]
    exact finiteZ
  have relationB :
      correspondence (f (5 * inc k)) (f (inc uniformizer ^ 4 * inc rho))
        (f (125 * inc k ^ 2 * inc e)) 0 z0 = 0 := by
    have parameterSquare : f (5 * inc k) = g (5 * k) := by
      simpa only [map_mul, map_ofNat] using coefficientSquare (5 * k)
    have realSquare :
        f (inc uniformizer ^ 4 * inc rho) = g (uniformizer ^ 4 * rho) := by
      simpa only [map_mul, map_pow] using coefficientSquare (uniformizer ^ 4 * rho)
    rw [parameterSquare, realSquare, exceptionalSquare]
    exact relationF
  have outside := exceptional_reciprocal_point_nonintegral
    (IsLocalRing.residue B) f (IsFractionRing.injective B F)
    (inc k) (inc rho) (inc e) (inc fiveFactor) (inc uniformizer) (inc scale) (inc center)
    z0 fiveB
    (by simpa only [map_zero] using incInjective.ne uniformizer_nonzero)
    (by simpa only [map_zero] using incInjective.ne five_factor_nonzero)
    (by simpa only [map_zero] using incInjective.ne parameter_nonzero)
    uniformizerB realB scaleB centerB finiteBPoint relationB
  have notInteger : ¬ IsLocalization.IsInteger B x0 := by
    rintro ⟨b, value⟩
    apply outside
    refine ⟨b, ?_⟩
    simp only [coefficientSquare, exceptionalSquare]
    exact value.trans coordinateF
  have polynomial :
      (P.map (algebraMap R B)).map (algebraMap B F) =
        PK.map (algebraMap K F) := by
    dsimp [PK]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    exact coefficientSquare
  refine ⟨F, finiteF, dvr, fraction, complete, finiteB, x0, y0, z0,
    firstImage, secondImage, imageZ, ?_, notInteger⟩
  rw [polynomial]
  exact finitePoints ()

#print axioms finite_exceptional_point

end
end BealCM.FiveFibre.GeometricOdd
