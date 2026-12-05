import IntegerGenericProducts
import NumberFieldIntegerModel
import NormalizedOpenDimension
import AllCharacteristics

namespace ProfiniteDomain.Spreading

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open OMA.S_mo_361229
open ProfiniteDomain.Decomposition

/-- A second integer localization after inverting an integer is the localization at
the product of the two integers. -/
noncomputable def iteratedIntegerOpenEquiv (A : Type) [CommRing A] (z w : ℤ) :
    Localization.Away ((z * w : ℤ) : A) ≃+*
      Localization.Away (w : Localization.Away (z : A)) := by
  let B := Localization.Away (z : A)
  let C := Localization.Away (w : B)
  letI : IsLocalization.Away (algebraMap A B (w : A)) C := by
    rw [map_intCast]
    infer_instance
  letI : IsLocalization.Away ((z * w : ℤ) : A) C := by
    rw [Int.cast_mul]
    exact IsLocalization.Away.mul' B C (z : A) (w : A)
  exact (IsLocalization.algEquiv (Submonoid.powers ((z * w : ℤ) : A)) _ C).toRingEquiv

/-- An isomorphism induces an isomorphism on matching principal integer opens. -/
noncomputable def integerOpenCongr {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B) (w : ℤ) : Localization.Away (w : A) ≃+* Localization.Away (w : B) :=
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (w : A))
    (T := Submonoid.powers (w : B)) _ _ e (by
      calc
        _ = Submonoid.powers (e.toMonoidHom (w : A)) :=
          Submonoid.map_powers e.toMonoidHom (w : A)
        _ = _ := congrArg Submonoid.powers
          ((show e.toMonoidHom (w : A) = e (w : A) from rfl).trans (map_intCast e w)))

theorem localized_target_dimension_le_one {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (z : ℤ) [Ring.KrullDimLE 1 (Localization.Away (z : R))] :
    Ring.KrullDimLE 1 (Localization.Away (z : S)) := by
  let A := Localization.Away (z : R)
  let B := Localization.Away (z : S)
  obtain ⟨σ,hσ⟩ := exists_localized_matching_dimensions e z
  apply Ring.krullDimLE_iff.mpr
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro M hm
  let m : MaximalSpectrum B := ⟨M, hm⟩
  obtain ⟨r, hr⟩ := σ.surjective m
  letI : M.IsPrime := hm.isPrime
  calc
    (M.height : WithBot ℕ∞) = ringKrullDim (Stalk m) :=
      (IsLocalization.AtPrime.ringKrullDim_eq_height M (Stalk m)).symm
    _ = ringKrullDim (Stalk r) := (hr ▸ hσ r).symm
    _ = (r.asIdeal.height : WithBot ℕ∞) := IsLocalization.AtPrime.ringKrullDim_eq_height _ _
    _ ≤ ringKrullDim A := Ideal.height_le_ringKrullDim_of_ne_top r.isMaximal.ne_top
    _ ≤ _ := Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 A)

/-- All nonzero rational integers remain regular on every integer open of a
completion-matched target of a characteristic-zero affine domain. -/
theorem regular_integers_on_target_open {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R] [CharZero R]
    (e : profCompl R ≃+* profCompl S) (z : ℤ) :
    Algebra.algebraMapSubmonoid (Localization.Away (z : S)) (nonZeroDivisors ℤ) ≤
      nonZeroDivisors (Localization.Away (z : S)) := by
  rintro _ ⟨w, hw, rfl⟩
  have hs : (w : S) ∈ nonZeroDivisors S := by
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    exact Reducedness.charZero_int_mul_injective e w (mem_nonZeroDivisors_iff_ne_zero.mp hw)
      (hx.trans (mul_zero _).symm)
  rw [show algebraMap ℤ (Localization.Away (z : S)) =
    Int.castRingHom (Localization.Away (z : S)) from Subsingleton.elim _ _]
  change (w : Localization.Away (z : S)) ∈ nonZeroDivisors _
  rw [← map_intCast (algebraMap S (Localization.Away (z : S))) w]
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (z : S))
    (Localization.Away (z : S)) hs

private theorem finite_rational_quotient_module (E : Type*) [AddCommGroup E]
    {m n : Module ℚ E} (h : @Module.Finite ℚ E _ _ m) : @Module.Finite ℚ E _ _ n :=
  (Subsingleton.elim m n) ▸ h

open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Every reduced, finite-type integer ring of dimension at most one on which all
nonzero integers act regularly admits a product of number-ring opens after a single
integer localization. The fields are the residue fields of its rational generic fiber. -/
theorem exists_numberRing_models_of_dimension_one (A : Type) [CommRing A]
    [Algebra.FiniteType ℤ A] [IsReduced A] [Ring.KrullDimLE 1 A]
    (hr : Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ) ≤ nonZeroDivisors A) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Type) (_ : ∀ i, Field (F i))
        (_ : ∀ i, NumberField (F i)) (w : ℤ), w ≠ 0 ∧
      Nonempty (Localization.Away (w : A) ≃+*
        ∀ i, Localization.Away (w : NumberField.RingOfIntegers (F i))) := by
  classical
  let T := ℚ ⊗[ℤ] A
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)
  letI : Ring.KrullDimLE 0 T := integer_generic_krullDimLE_zero A T
  letI : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing ℚ T
  letI : IsArtinianRing T := isArtinianRing_iff_krullDimLE_zero.mpr inferInstance
  letI : IsReduced T := isReduced_localizationPreserves M T inferInstance
  let I := MaximalSpectrum T
  let F := fun i : I => T ⧸ i.asIdeal
  letI : Fintype I := Fintype.ofFinite I
  letI : Module.Finite ℚ T := integer_generic_module_finite A T
  have hfd (i : I) : Module.Finite ℚ (T ⧸ i.asIdeal) := inferInstance
  letI (i : I) : Field (F i) := Ideal.Quotient.field i.asIdeal
  letI (i : I) : CharZero (F i) := charZero_of_injective_ringHom (algebraMap ℚ (F i)).injective
  letI (i : I) : NumberField (F i) := {
    to_charZero := inferInstance
    to_finiteDimensional := finite_rational_quotient_module (F i) (hfd i) }
  exact ⟨I, inferInstance, F, inferInstance, inferInstance,
    exists_numberRing_product_integer_open A T (IsLocalization.injective T hr)
      F (IsArtinianRing.equivPi T).toRingEquiv⟩

end ProfiniteDomain.Spreading
