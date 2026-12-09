import FiveGenericOddPoints
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.LocalRing.RingHom.Basic

open Polynomial

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

/-- The localization at the actual geometric point ideal. -/
abbrev pointLocalOrder {k : Type*} [Field k]
    (P : k[X]) (u v : k) (point : v ^ 2 = P.eval u) :=
  letI : (pointIdeal P u v).IsMaximal := point_maximal P u v point
  Localization.AtPrime (pointIdeal P u v)

/-- Evaluation at an actual affine point extends to its actual local
ring and is a surjective local homomorphism to the coefficient field. -/
theorem point_localization_evaluation
    {k : Type*} [Field k] (P : k[X]) (u v : k) (point : v ^ 2 = P.eval u) :
    letI : (pointIdeal P u v).IsMaximal := point_maximal P u v point
    let A := Localization.AtPrime (pointIdeal P u v)
    ∃ red : A →+* k, IsLocalHom red ∧ Function.Surjective red ∧
      ∀ a, red (algebraMap (doubleCover P) A a) = evalPoint P u v point a := by
  letI : (pointIdeal P u v).IsMaximal := point_maximal P u v point
  let m := pointIdeal P u v
  let A := Localization.AtPrime m
  let evaluation := evalPoint P u v point
  have units (a : m.primeCompl) : IsUnit (evaluation a) := by
    apply isUnit_iff_ne_zero.mpr
    intro zero
    apply a.property
    rw [point_kernel P u v point]
    exact zero
  let red : A →+* k := IsLocalization.lift units
  have coefficients (a : doubleCover P) :
      red (algebraMap (doubleCover P) A a) = evaluation a :=
    IsLocalization.lift_eq units a
  have localMap : IsLocalHom red := IsLocalHom.mk fun x unit => by
    obtain ⟨a, d, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl x
    apply (IsLocalization.AtPrime.isUnit_mk'_iff A m a d).mpr
    intro member
    have zero : evaluation a = 0 := by
      rw [point_kernel P u v point] at member
      exact member
    have product := congrArg red (IsLocalization.mk'_spec A a d)
    rw [map_mul, coefficients, coefficients, zero] at product
    exact unit.ne_zero ((mul_eq_zero.mp product).resolve_right (units d).ne_zero)
  refine ⟨red, localMap, ?_, coefficients⟩
  intro a
  refine ⟨algebraMap (doubleCover P) A (scalar P a), ?_⟩
  rw [coefficients]
  simp [evaluation, evalPoint, scalar]

/-- The actual affine point localization embeds in the original
function field, which remains its fraction field under this map. -/
theorem point_localization_fraction_field
    {k : Type*} [Field k] (P : k[X]) [IsDomain (doubleCover P)]
    (u v : k) (point : v ^ 2 = P.eval u) :
    letI : (pointIdeal P u v).IsMaximal := point_maximal P u v point
    let A := Localization.AtPrime (pointIdeal P u v)
    let F := FractionRing (doubleCover P)
    ∃ inclusion : A →+* F, Function.Injective inclusion ∧
      (∀ a, inclusion (algebraMap (doubleCover P) A a) =
        algebraMap (doubleCover P) F a) ∧
      letI : Algebra A F := inclusion.toAlgebra
      IsScalarTower (doubleCover P) A F ∧ IsFractionRing A F := by
  letI : (pointIdeal P u v).IsMaximal := point_maximal P u v point
  let m := pointIdeal P u v
  let A := Localization.AtPrime m
  let F := FractionRing (doubleCover P)
  let j := algebraMap (doubleCover P) F
  have units (a : m.primeCompl) : IsUnit (j a) := by
    have nonzero : (a : doubleCover P) ≠ 0 :=
      mem_nonZeroDivisors_iff_ne_zero.mp (m.primeCompl_le_nonZeroDivisors a.property)
    apply isUnit_iff_ne_zero.mpr
    simpa only [map_zero] using (IsFractionRing.injective (doubleCover P) F).ne nonzero
  let inclusion : A →+* F := IsLocalization.lift units
  have coefficients (a : doubleCover P) :
      inclusion (algebraMap (doubleCover P) A a) = j a :=
    IsLocalization.lift_eq units a
  have injective : Function.Injective inclusion := by
    apply (IsLocalization.lift_injective_iff units).mpr
    intro a b
    constructor
    · intro equal
      exact congrArg j ((FaithfulSMul.algebraMap_injective (doubleCover P) A) equal)
    · intro equal
      exact congrArg (algebraMap (doubleCover P) A)
        ((IsFractionRing.injective (doubleCover P) F) equal)
  letI : Algebra A F := inclusion.toAlgebra
  have faithful : FaithfulSMul A F :=
    (faithfulSMul_iff_algebraMap_injective A F).mpr injective
  letI := faithful
  have tower : IsScalarTower (doubleCover P) A F :=
    IsScalarTower.of_algebraMap_eq fun a => (coefficients a).symm
  have fraction : IsFractionRing A F := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨a, b, _, value⟩ := IsFractionRing.div_surjective (doubleCover P) z
    refine ⟨algebraMap (doubleCover P) A a, algebraMap (doubleCover P) A b, ?_⟩
    change z = inclusion (algebraMap (doubleCover P) A a) /
      inclusion (algebraMap (doubleCover P) A b)
    rw [coefficients, coefficients]
    exact value.symm
  exact ⟨inclusion, injective, coefficients, tower, fraction⟩

#print axioms point_localization_evaluation
#print axioms point_localization_fraction_field

end
end BealCM.FiveFibre.ProjectiveCorrespondence
