import FiveProjectiveClassPullback
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.Algebra.Ring.CharZero

open scoped nonZeroDivisors

namespace BealCM.RealCorrespondence
noncomputable section

/-- Transporting a finite projection through an actual function-field
isomorphism produces the concrete finite Dedekind normalization. -/
theorem finite_projection_normalization
    {R F L : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
    [Field F] [Field L]
    (e : FractionRing R ≃+* F) (ψ : F →+* L)
    (finite : letI : Algebra F L := ψ.toAlgebra; FiniteDimensional F L) :
    let M := FractionRing R
    let θ := ψ.comp e.toRingHom
    letI : Algebra M L := θ.toAlgebra
    letI : Algebra R L := (θ.comp (algebraMap R M)).toAlgebra
    let C := integralClosure R L
    IsDedekindDomain C ∧ IsFractionRing C L ∧
      Module.Finite R C ∧ Module.IsTorsionFree R C := by
  let M := FractionRing R
  let θ := ψ.comp e.toRingHom
  let : Algebra F L := ψ.toAlgebra
  have : FiniteDimensional F L := finite
  let : Algebra M F := e.toRingHom.toAlgebra
  let : Algebra M L := θ.toAlgebra
  have : IsScalarTower M F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let E : M ≃ₐ[M] F := { e with commutes' := fun _ => rfl }
  have : FiniteDimensional M F := E.toLinearEquiv.finiteDimensional
  have : FiniteDimensional M L := Module.Finite.trans F L
  let : Algebra R L := (θ.comp (algebraMap R M)).toAlgebra
  have : IsScalarTower R M L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : CharZero M :=
    (RingHom.charZero_iff (IsFractionRing.injective R M)).mp inferInstance
  let C := integralClosure R L
  have : Module.IsTorsionFree R L := Module.IsTorsionFree.trans_faithfulSMul R M L
  have : Module.Finite R C := IsIntegralClosure.finite R M L C
  have : IsDedekindDomain C := integralClosure.isDedekindDomain R M L
  have : IsFractionRing C L :=
    IsIntegralClosure.isFractionRing_of_finite_extension R M L C
  have : Module.IsTorsionFree R C := IsIntegralClosure.isTorsionFree R L
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

#print axioms finite_projection_normalization

end
end BealCM.RealCorrespondence
