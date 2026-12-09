import FiveClassNorm
import FiveGenericOddPoints
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.LinearAlgebra.Dimension.Free

open Polynomial
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

section FiniteCurves
variable (k R S : Type*) [Field k] [IsAlgClosed k]
    [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    [Algebra.FiniteType k R] [Module.Finite R S]

include k

/-- A geometric prime in a finite extension of affine curve rings has
residue degree one over its actual contracted prime. -/
theorem geometric_prime_inertia_degree (M : Ideal S) [M.IsMaximal] :
    M.inertiaDeg R = 1 := by
  let p := M.under R
  have : p.IsMaximal := inferInstance
  let : Field (R ⧸ p) := Ideal.Quotient.field p
  let : Field (S ⧸ M) := Ideal.Quotient.field M
  have : Algebra.FiniteType k S :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k R) inferInstance
  have : Module.Finite k (S ⧸ M) :=
    finite_of_finite_type_of_isJacobsonRing k (S ⧸ M)
  have constants : Function.Bijective (algebraMap k (S ⧸ M)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  have quotient_surjective :
      Function.Surjective (algebraMap (R ⧸ p) (S ⧸ M)) := by
    intro z
    obtain ⟨c, value⟩ := constants.surjective z
    refine ⟨Ideal.Quotient.mk p (algebraMap k R c), ?_⟩
    change algebraMap (R ⧸ p) (S ⧸ M)
      (algebraMap R (R ⧸ p) (algebraMap k R c)) = z
    rw [← IsScalarTower.algebraMap_apply R (R ⧸ p) (S ⧸ M),
      ← IsScalarTower.algebraMap_apply k R (S ⧸ M)]
    exact value
  let equivalence : (R ⧸ p) ≃ₐ[R ⧸ p] (S ⧸ M) :=
    AlgEquiv.ofBijective (Algebra.ofId (R ⧸ p) (S ⧸ M))
      ⟨(algebraMap (R ⧸ p) (S ⧸ M)).injective, quotient_surjective⟩
  rw [Ideal.inertiaDeg_eq_of_isMaximal p M]
  exact Module.nonempty_algEquiv_iff_finrank_eq_one.mp ⟨equivalence⟩

variable [IsDedekindDomain R] [IsDedekindDomain S]
    [Module.IsTorsionFree R S] [PerfectField (FractionRing R)]

/-- The genuine relative ideal norm of a geometric prime is precisely
its contraction to the target curve. -/
theorem geometric_prime_norm (M : Ideal S) [M.IsMaximal] :
    Ideal.relNorm R M = M.under R := by
  rw [Ideal.relNorm_eq_pow_of_isMaximal M (M.under R),
    geometric_prime_inertia_degree k R S M, pow_one]

end FiniteCurves

section PointNorm
variable {k S : Type*} [Field k] [IsAlgClosed k]
    [CommRing S] [IsDedekindDomain S]
    (P : k[X]) [IsDedekindDomain (doubleCover P)]
    [Algebra k S] [Algebra (doubleCover P) S]
    [IsScalarTower k (doubleCover P) S]
    [Module.Finite (doubleCover P) S] [Module.IsTorsionFree (doubleCover P) S]
    [PerfectField (FractionRing (doubleCover P))]

/-- An actual evaluation of the normalization whose second projection
is a specified target point pushes that prime to the target point
ideal with multiplicity one. -/
theorem geometric_evaluation_norm
    (evaluation : S →+* k) (surjective : Function.Surjective evaluation)
    (u v : k) (point : v ^ 2 = P.eval u)
    (compatible : evaluation.comp (algebraMap (doubleCover P) S) =
      evalPoint P u v point) :
    Ideal.relNorm (doubleCover P) (RingHom.ker evaluation) = pointIdeal P u v := by
  have : Algebra.FiniteType k (doubleCover P) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k k[X]) inferInstance
  have : (RingHom.ker evaluation).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective evaluation surjective
  rw [geometric_prime_norm k (doubleCover P) S (RingHom.ker evaluation),
    point_kernel P u v point]
  change RingHom.ker (evaluation.comp (algebraMap (doubleCover P) S)) =
    RingHom.ker (evalPoint P u v point)
  rw [compatible]

end PointNorm

#print axioms geometric_prime_inertia_degree
#print axioms geometric_prime_norm
#print axioms geometric_evaluation_norm

end
end BealCM.FiveFibre.ProjectiveCorrespondence
