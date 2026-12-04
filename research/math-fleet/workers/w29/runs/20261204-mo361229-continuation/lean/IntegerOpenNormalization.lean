module

public import NormalizationCover
public import GenericNormalizationCoordinates
public import IntegerOpenHeight
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.FiniteStability

@[expose] public section

namespace ProfiniteDomain.Components

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Rational normalization with lifted coordinates descends to one integer open. -/
theorem exists_integer_open_normalization_of_generic (A B : Type)
    [CommRing A] [CommRing B] [Algebra.FiniteType ℤ A]
    [Algebra A B] [Algebra ℚ B] [Algebra.FiniteType ℚ B] [Nontrivial B]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) B] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ n : ℕ,
      ∃ f : MvPolynomial (Fin n) (Localization.Away z) →+* Localization.Away (z : A),
        Function.Injective f ∧ RingHom.IsIntegral
          (R := MvPolynomial (Fin n) (Localization.Away z))
          (A := Localization.Away (z : A)) f := by
  classical
  obtain ⟨n, g, hg, hgi, hx⟩ := exists_lifted_generic_normalization A B
  choose x hx using hx
  let C := MvPolynomial (Fin n) ℤ
  let C' := MvPolynomial (Fin n) ℚ
  let h : C →ₐ[ℤ] A := MvPolynomial.aeval x
  letI : Algebra C C' := MvPolynomial.algebraMvPolynomial
  have hcomm : (algebraMap A B).comp h.toRingHom =
      g.toRingHom.comp (algebraMap C C') := by
    apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · intro i
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        h, MvPolynomial.aeval_X, MvPolynomial.algebraMap_def, MvPolynomial.map_X] using hx i
  have hh : Function.Injective h := by
    intro p q hpq
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    apply hg
    change g (algebraMap C C' p) = g (algebraMap C C' q)
    exact (DFunLike.congr_fun hcomm p).symm.trans
      ((congrArg (algebraMap A B) hpq).trans (DFunLike.congr_fun hcomm q))
  letI : Algebra C A := h.toRingHom.toAlgebra
  letI : Algebra C B := ((algebraMap A B).comp h.toRingHom).toAlgebra
  letI : Algebra C' B := g.toRingHom.toAlgebra
  letI : IsScalarTower C A B := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower C C' B := IsScalarTower.of_algebraMap_eq' hcomm
  letI : Algebra.FiniteType C A := Algebra.FiniteType.of_restrictScalars_finiteType ℤ C A
  letI : Algebra.IsIntegral C' B := ⟨hgi⟩
  let M := Algebra.algebraMapSubmonoid C (nonZeroDivisors ℤ)
  letI : IsLocalization M C' := by
    change IsLocalization ((nonZeroDivisors ℤ).map MvPolynomial.C) C'
    infer_instance
  have hM : Algebra.algebraMapSubmonoid A M =
      Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ) := by
    ext a
    simp only [M, Algebra.algebraMapSubmonoid, Submonoid.mem_map]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hza⟩
      exact ⟨z, hz, by simpa only [← IsScalarTower.algebraMap_apply] using hza⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨algebraMap ℤ C z, ⟨z, hz, rfl⟩, (IsScalarTower.algebraMap_apply ℤ C A z).symm⟩
  letI : IsLocalization (Algebra.algebraMapSubmonoid A M) B := hM.symm ▸ inferInstance
  obtain ⟨c, hc⟩ := exists_one_integral_open (A := A) (C' := C') (A' := B) M
  obtain ⟨z, hz, hzc⟩ := c.property
  have hz0 : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
  let L := MvPolynomial (Fin n) (Localization.Away z)
  let T := Localization.Away (z : A)
  letI : Algebra C L := MvPolynomial.algebraMvPolynomial
  letI : Algebra C T := ((algebraMap A T).comp h.toRingHom).toAlgebra
  letI : IsScalarTower C A T := IsScalarTower.of_algebraMap_eq' rfl
  have hcA : algebraMap C A (c : C) = (z : A) := by
    rw [← hzc]
    exact (IsScalarTower.algebraMap_apply ℤ C A z).symm
  letI : IsLocalization.Away (c : C) L := by
    rw [← hzc]
    change IsLocalization (Submonoid.powers (MvPolynomial.C z)) L
    rw [← Submonoid.map_powers]
    infer_instance
  letI : IsLocalization.Away (algebraMap C A (c : C)) T := hcA.symm ▸ inferInstance
  letI : Algebra L T := localizationAlgebra (Submonoid.powers (c : C)) A
  letI : IsScalarTower C L T :=
    isScalarTower_localizationAlgebra (Submonoid.powers (c : C)) A
  have hu : IsUnit (algebraMap C L (c : C)) :=
    IsLocalization.map_units L ⟨c, Submonoid.mem_powers (c : C)⟩
  letI : Algebra.IsIntegral L T := hc L T hu
  refine ⟨z, hz0, n, algebraMap L T, ?_, ?_⟩
  · exact localizationAlgebra_injective (M := Submonoid.powers (c : C)) (S := A) L T hh
  · exact fun t => Algebra.IsIntegral.isIntegral t

/-- The descended polynomial normalization makes closed local dimension uniform. -/
theorem exists_uniform_integer_open_dimension_of_generic (A B : Type)
    [CommRing A] [CommRing B] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    [Algebra A B] [Algebra ℚ B] [Algebra.FiniteType ℚ B] [Nontrivial B]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) B] :
    ∃ z : ℤ, z ≠ 0 ∧ ∀ m : MaximalSpectrum (Localization.Away (z : A)),
      ringKrullDim (Localization.AtPrime m.1) =
        ringKrullDim (Localization.Away (z : A)) := by
  obtain ⟨z, hz, n, f, hf, hfi⟩ := exists_integer_open_normalization_of_generic A B
  let T := Localization.Away (z : A)
  have hza : (z : A) ≠ 0 := Int.cast_ne_zero.mpr hz
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T
    (powers_le_nonZeroDivisors_of_noZeroDivisors hza)
  let D := MvPolynomial (Fin n) (Localization.Away z)
  letI : Algebra D T := f.toAlgebra
  letI : FaithfulSMul D T := (faithfulSMul_iff_algebraMap_injective D T).mpr hf
  letI : Algebra.IsIntegral D T := ⟨hfi⟩
  refine ⟨z, hz, fun m => ?_⟩
  exact localDimension_eq_global_of_integer_open_normalization z hz n T m.1

open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- A characteristic-zero affine integral integer algebra has an injective
integral polynomial normalization after inverting a nonzero integer. -/
theorem exists_integer_open_normalization (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ n : ℕ,
      ∃ f : MvPolynomial (Fin n) (Localization.Away z) →+* Localization.Away (z : A),
        Function.Injective f ∧ RingHom.IsIntegral
          (R := MvPolynomial (Fin n) (Localization.Away z))
          (A := Localization.Away (z : A)) f := by
  let B := ℚ ⊗[ℤ] A
  have hM : Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ) ≤ nonZeroDivisors A := by
    rintro r ⟨z, hz, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero
      (Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz))
  letI : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hM
  exact exists_integer_open_normalization_of_generic A B

/-- Every closed point has the global dimension on some principal integer open. -/
theorem exists_uniform_integer_open_dimension (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∀ m : MaximalSpectrum (Localization.Away (z : A)),
      ringKrullDim (Localization.AtPrime m.1) =
        ringKrullDim (Localization.Away (z : A)) := by
  obtain ⟨z, hz, n, f, hf, hfi⟩ := exists_integer_open_normalization A
  let T := Localization.Away (z : A)
  have hza : (z : A) ≠ 0 := Int.cast_ne_zero.mpr hz
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T
    (powers_le_nonZeroDivisors_of_noZeroDivisors hza)
  let D := MvPolynomial (Fin n) (Localization.Away z)
  letI : Algebra D T := f.toAlgebra
  letI : FaithfulSMul D T := (faithfulSMul_iff_algebraMap_injective D T).mpr hf
  letI : Algebra.IsIntegral D T := ⟨hfi⟩
  refine ⟨z, hz, fun m => ?_⟩
  exact localDimension_eq_global_of_integer_open_normalization z hz n T m.1

end ProfiniteDomain.Components
