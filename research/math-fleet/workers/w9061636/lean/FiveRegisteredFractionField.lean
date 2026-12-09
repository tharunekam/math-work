import FiveRegisteredIntegralRoots
import FiveFiniteFractionField

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem binary_algebraMap {R : Type*} [CommRing R] (a r : R) :
    algebraMap R (BinaryRing a) r = constant a r := rfl

/-- The three monic radical steps form a finite module over the original
coefficient ring. -/
theorem binary_finite {R : Type*} [CommRing R] (a : R) :
    Module.Finite R (BinaryRing a) := by
  haveI : Module.Finite R (Cyclo R) := cyclo_monic.finite_adjoinRoot
  haveI : Module.Finite (Cyclo R) (KummerRing a) :=
    (Polynomial.monic_X_pow_sub_C _ (by decide : 5 ≠ 0)).finite_adjoinRoot
  haveI : Module.Finite R (KummerRing a) := Module.Finite.trans (Cyclo R) (KummerRing a)
  haveI : Module.Finite (KummerRing a) (BinaryRing a) :=
    (Polynomial.monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).finite_adjoinRoot
  exact Module.Finite.trans (KummerRing a) (BinaryRing a)

theorem registered_base_injective (y : ℤ) (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21) :
    Function.Injective (algebraMap ℤ_[5] (BinaryRing (-12 * (y : ℤ_[5])))) := by
  let a := -12 * (y : ℤ_[5])
  haveI : IsDomain (BinaryRing a) := registered_integral_domain y hc
  apply InertiaSupport.dvr_map_injective _ (5 : ℤ_[5]) PadicInt.prime_p.irreducible
  simpa only [map_ofNat] using registered_five_ne_zero y hc

/-- The fraction field of the actual registered coefficient order is a
finite extension of Q5, with its scalar tower constructed from the
fraction-ring universal property. -/
theorem registered_fraction_field_data (y : ℤ)
    (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21) :
    let A := BinaryRing (-12 * (y : ℤ_[5]))
    letI : IsDomain A := registered_integral_domain y hc
    let F := FractionRing A
    letI : Algebra ℤ_[5] F :=
      ((algebraMap A F).comp (algebraMap ℤ_[5] A)).toAlgebra
    ∃ coefficientAlgebra : Algebra ℚ_[5] F, letI := coefficientAlgebra
      IsScalarTower ℤ_[5] ℚ_[5] F ∧ FiniteDimensional ℚ_[5] F := by
  let a := -12 * (y : ℤ_[5])
  let A := BinaryRing a
  haveI : IsDomain A := registered_integral_domain y hc
  let F := FractionRing A
  letI : Algebra ℤ_[5] F :=
    ((algebraMap A F).comp (algebraMap ℤ_[5] A)).toAlgebra
  haveI : IsScalarTower ℤ_[5] A F := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Module.Finite ℤ_[5] A := binary_finite a
  have injective : Function.Injective (algebraMap ℤ_[5] F) :=
    (IsFractionRing.injective A F).comp (registered_base_injective y hc)
  let h : ℚ_[5] →+* F := IsFractionRing.lift (K := ℚ_[5]) injective
  let coefficientAlgebra : Algebra ℚ_[5] F := h.toAlgebra
  letI : Algebra ℚ_[5] F := coefficientAlgebra
  haveI : IsScalarTower ℤ_[5] ℚ_[5] F :=
    IsScalarTower.of_algebraMap_eq (fun r =>
      (IsFractionRing.lift_algebraMap injective r).symm)
  exact ⟨coefficientAlgebra, inferInstance,
    InertiaSupport.finite_fraction_extension ℤ_[5] A ℚ_[5] F injective⟩

#print axioms binary_finite
#print axioms registered_base_injective
#print axioms registered_fraction_field_data
end
end BealCM.FiveFibre.IntegralTower
