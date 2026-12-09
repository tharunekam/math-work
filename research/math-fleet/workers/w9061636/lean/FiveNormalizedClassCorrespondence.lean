import FiveFiniteCorrespondenceNormalization
import FiveReciprocalFunctionEquiv

open Polynomial
open scoped nonZeroDivisors

namespace BealCM.RealCorrespondence
open BealCM.FiveFibre BealCM.FiveFibre.IntegralTower
open BealCM.FiveFibre.GeometricOdd BealCM.FiveFibre.ProjectiveCorrespondence
noncomputable section

/-- The normalized correspondence acts on the actual odd-curve class
group. Both field projections and the birational identification are
actual maps, and the normalization is the concrete integral closure. -/
def normalizedClassCorrespondence
    {K F L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Field L]
    (P : K[X]) [IsDedekindDomain (doubleCover P)]
    (degree : P.natDegree = 5)
    (smooth : ∀ u v : K, v ^ 2 = P.eval u →
      P.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0)
    (e : FractionRing (doubleCover P) ≃+* F)
    (first second : F →+* L)
    (finite : letI : Algebra F L := second.toAlgebra; FiniteDimensional F L)
    (coefficients : ∀ a : K,
      first (e (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P a))) =
      second (e (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P a)))) :
    ClassGroup (doubleCover P) →* ClassGroup (doubleCover P) := by
  let R := doubleCover P
  let M := FractionRing R
  let g := algebraMap R M
  let θ := second.comp e.toRingHom
  let : Algebra M L := θ.toAlgebra
  let : Algebra R L := (θ.comp g).toAlgebra
  have : IsScalarTower R M L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : CharZero R :=
    (RingHom.charZero_iff (scalar P).injective).mp inferInstance
  let C := integralClosure R L
  obtain ⟨dedekind, fraction, finiteC, torsionFree⟩ :=
    finite_projection_normalization e second finite
  have : IsDedekindDomain C := dedekind
  have : IsFractionRing C L := fraction
  have : Module.Finite R C := finiteC
  have : Module.IsTorsionFree R C := torsionFree
  let j : R →+* L := (first.comp e.toRingHom).comp g
  have injective : Function.Injective j :=
    first.injective.comp (e.injective.comp (IsFractionRing.injective R M))
  let c : K →+* C := (algebraMap R C).comp (scalar P)
  have compatible (a : K) : j (scalar P a) = algebraMap C L (c a) := by
    change j (scalar P a) = algebraMap C L (algebraMap R C (scalar P a))
    rw [← IsScalarTower.algebraMap_apply R C L]
    exact coefficients a
  exact projectiveClassCorrespondence P c degree smooth j injective compatible

#print axioms normalizedClassCorrespondence

end
end BealCM.RealCorrespondence
