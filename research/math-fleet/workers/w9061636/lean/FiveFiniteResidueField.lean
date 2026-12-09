import FiveFiniteExtensionComplete
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

namespace BealCM.FiveFibre.InertiaSupport
noncomputable section

/-- The actual integral closure in a finite separable field extension has finite residue
whenever the original DVR has finite residue and this closure is local. -/
theorem finite_residue_integral_closure
    {R F E : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field E] [Algebra F E] [Algebra R E] [IsScalarTower R F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [IsLocalRing (integralClosure R E)] :
    Finite (IsLocalRing.ResidueField (integralClosure R E)) := by
  let C := integralClosure R E
  have : Module.Finite R C := IsIntegralClosure.finite R F E C
  have : Module.IsTorsionFree R E := Module.IsTorsionFree.trans_faithfulSMul R F E
  have : Module.IsTorsionFree R C := IsIntegralClosure.isTorsionFree R E
  have : FaithfulSMul R C := inferInstance
  exact IsLocalRing.ResidueField.finite_of_finite (R := R) (S := C) inferInstance

#print axioms finite_residue_integral_closure

end
end BealCM.FiveFibre.InertiaSupport
