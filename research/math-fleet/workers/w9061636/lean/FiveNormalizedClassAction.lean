import FiveNormalizedClassCorrespondence
import FiveNormalizationAction
import FiveProjectiveClassAction

open Polynomial

namespace BealCM.RealCorrespondence

open BealCM.FiveFibre BealCM.FiveFibre.IntegralTower
open BealCM.FiveFibre.GeometricOdd BealCM.FiveFibre.ProjectiveCorrespondence
noncomputable section

/-- The endomorphism built from the concrete normalized correspondence
commutes with an actual coefficient action whose two field projection
squares commute. The integral normalization action is constructed here. -/
theorem normalized_class_correspondence_semilinear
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
      second (e (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P a))))
    (alpha : doubleCover P ≃+* doubleCover P) (sigma : K ≃+* K)
    (Phi : F ≃+* F) (Gamma : L ≃+* L)
    (source_square : ∀ z : doubleCover P,
      Phi (e (algebraMap (doubleCover P) (FractionRing (doubleCover P)) z)) =
        e (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (alpha z)))
    (first_square : ∀ z, Gamma (first z) = first (Phi z))
    (second_square : ∀ z, Gamma (second z) = second (Phi z))
    (coefficient_action : ∀ c, alpha (scalar P c) = scalar P (sigma c))
    (a b d : K) (nonzeroB : b ≠ 0) (nonzeroD : d ≠ 0)
    (abscissa : alpha (xcoord P) = scalar P a + scalar P b * xcoord P)
    (ordinate : alpha (ycoord P) = scalar P d * ycoord P)
    (D : ClassGroup (doubleCover P)) :
    normalizedClassCorrespondence P degree smooth e first second finite coefficients
        (classEquiv alpha D) =
      classEquiv alpha
        (normalizedClassCorrespondence P degree smooth e first second finite coefficients D) := by
  let R := doubleCover P
  let M := FractionRing R
  let g := algebraMap R M
  let theta := second.comp e.toRingHom
  let : Algebra M L := theta.toAlgebra
  let : Algebra R L := (theta.comp g).toAlgebra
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
  have compatible (z : K) : j (scalar P z) = algebraMap C L (c z) := by
    change j (scalar P z) = algebraMap C L (algebraMap R C (scalar P z))
    rw [← IsScalarTower.algebraMap_apply R C L]
    exact coefficients z
  have base_square (z : R) :
      Gamma (algebraMap R L z) = algebraMap R L (alpha z) := by
    change Gamma (second (e (g z))) = second (e (g (alpha z)))
    rw [second_square, source_square]
  let beta : C ≃+* C := normalizationAction alpha Gamma base_square
  have first_projection (z : R) : Gamma (j z) = j (alpha z) := by
    change Gamma (first (e (g z))) = first (e (g (alpha z)))
    rw [first_square, source_square]
  have ambient (z : C) :
      Gamma (algebraMap C L z) = algebraMap C L (beta z) :=
    (normalization_action_apply alpha Gamma base_square z).symm
  have second_projection (z : R) :
      beta (algebraMap R C z) = algebraMap R C (alpha z) :=
    normalization_action_coefficients alpha Gamma base_square z
  change projectiveClassCorrespondence P c degree smooth j injective compatible
      (classEquiv alpha D) =
    classEquiv alpha (projectiveClassCorrespondence P c degree smooth j injective compatible D)
  exact projective_class_correspondence_semilinear P c degree smooth j injective compatible
    alpha sigma beta Gamma ambient first_projection coefficient_action a b d
    nonzeroB nonzeroD abscissa ordinate second_projection D

#print axioms normalized_class_correspondence_semilinear

end
end BealCM.RealCorrespondence
