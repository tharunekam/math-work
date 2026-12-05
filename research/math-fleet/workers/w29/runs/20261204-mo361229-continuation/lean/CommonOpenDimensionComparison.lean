import ArithmeticMonicDimension
import NumberFieldTargetModels
import IntegerOpenNormalization

namespace ProfiniteDomain.Components

open ProfiniteDomain.Decomposition
open ProfiniteDomain.Spreading

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Interchanging localization at a rational integer with localization at an
arbitrary ring element preserves the entire resulting open. -/
noncomputable def swap_integer_principal_opens (A : Type) [CommRing A] (a : A) (z : ℤ) :
    Localization.Away (algebraMap A (Localization.Away (z : A)) a) ≃+*
      Localization.Away (z : Localization.Away a) := by
  let Az := Localization.Away (z : A)
  let Aa := Localization.Away a
  let L := Localization.Away (algebraMap A Az a)
  let M := Localization.Away (z : Aa)
  letI : IsLocalization.Away (algebraMap A Aa (z : A)) M := by
    rw [map_intCast]
    infer_instance
  letI : IsLocalization.Away (a * (z : A)) L := IsLocalization.Away.mul Az L (z : A) a
  letI : IsLocalization.Away (a * (z : A)) M := IsLocalization.Away.mul' Aa M a (z : A)
  exact (IsLocalization.algEquiv (Submonoid.powers (a * (z : A))) L M).toRingEquiv

private theorem finiteType_integer_congr {A : Type} [CommRing A] {a b : Algebra ℤ A}
    (h : @Algebra.FiniteType ℤ A _ _ a) : @Algebra.FiniteType ℤ A _ _ b :=
  (Subsingleton.elim a b) ▸ h

/-- Given isomorphic nonempty principal opens of an affine arithmetic domain A
and a model B with common closed stalk dimension D, every uniform integer open of
A has global dimension D. The two principal-open denominators are arbitrary. -/
theorem dimension_uniform_integer_open_of_common_model {A B : Type} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [CharZero A] [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B]
    (a : A) (ha : a ≠ 0) (b : B) (hb : b ≠ 0) (e : Localization.Away a ≃+* Localization.Away b)
    (z : ℤ) (hz : z ≠ 0)
    (hA : ∀ m : MaximalSpectrum (Localization.Away (z : A)), ringKrullDim (Stalk m) =
      ringKrullDim (Localization.Away (z : A)))
    (D : WithBot ℕ∞) (hB : ∀ m : MaximalSpectrum B, ringKrullDim (Stalk m) = D) :
    ringKrullDim (Localization.Away (z : A)) = D := by
  let Az := Localization.Away (z : A)
  let Aa := Localization.Away a
  let Bb := Localization.Away b
  have hza : (z : A) ≠ 0 := Int.cast_ne_zero.mpr hz
  have regularZ := powers_le_nonZeroDivisors_of_noZeroDivisors hza
  have regularA := powers_le_nonZeroDivisors_of_noZeroDivisors ha
  have regularB := powers_le_nonZeroDivisors_of_noZeroDivisors hb
  letI : IsDomain Az := IsLocalization.isDomain_of_le_nonZeroDivisors Az regularZ
  letI : IsDomain Bb := IsLocalization.isDomain_of_le_nonZeroDivisors Bb regularB
  letI : CharZero Aa := charZero_of_injective_ringHom (IsLocalization.injective Aa regularA)
  letI : CharZero Bb := charZero_of_injective_ringHom (f := e.toRingHom) e.injective
  have hza' : algebraMap A Az a ≠ 0 := (map_ne_zero_iff _ (IsLocalization.injective Az regularZ)).mpr ha
  have hzb : (z : Bb) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hftA : Algebra.FiniteType ℤ Az := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have hftB : Algebra.FiniteType ℤ Bb := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have hBb := (principal_open_dimension_of_uniform_closed_stalks B D hB b hb).1
  exact @dimension_eq_of_common_principal_open Az Bb _ _ _ _
    (finiteType_integer_congr hftA) (finiteType_integer_congr hftB)
    _ hza' _ hzb ((swap_integer_principal_opens A a z).trans (integerOpenCongr e z)) hA D hBb

/-- A common birational chart with a model of known uniform closed dimension
produces an actual principal integer open of A with that dimension at every
closed stalk and at its generic dimension bound. -/
theorem exists_integer_open_of_common_model_dimension {A B : Type} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [CharZero A] [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B]
    (a : A) (ha : a ≠ 0) (b : B) (hb : b ≠ 0) (e : Localization.Away a ≃+* Localization.Away b)
    (D : WithBot ℕ∞) (hB : ∀ m : MaximalSpectrum B, ringKrullDim (Stalk m) = D) :
    ∃ z : ℤ, z ≠ 0 ∧ ringKrullDim (Localization.Away (z : A)) = D ∧
      ∀ m : MaximalSpectrum (Localization.Away (z : A)), ringKrullDim (Stalk m) = D := by
  obtain ⟨z, hz, hA⟩ := exists_uniform_integer_open_dimension A
  have hdim := dimension_uniform_integer_open_of_common_model a ha b hb e z hz hA D hB
  exact ⟨z, hz, hdim, fun m => (hA m).trans hdim⟩

end ProfiniteDomain.Components
