import FiveClosedInversionOpen
import FiveCommonOpenLocalization
import FiveClassMapFunctor
import FiveLocalizedOddTorsion
import Mathlib.RingTheory.DedekindDomain.Dvr

open Polynomial
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.CommonOpen
noncomputable section
open IntegralTower GeometricOdd

variable (k : Type*) [Field k]

private theorem closed_evaluation_equation :
    closedY k ^ 2 =
      ((branchPolynomial (0 : k)).map (closedConstants k)).eval (closedX k) := by
  simpa [branchPolynomial] using closed_equation k

private theorem closed_evaluation_eq :
    evaluateDoubleCover (closedConstants k) (branchPolynomial (0 : k))
      (closedX k) (closedY k) (closed_evaluation_equation k) =
        algebraMap (CurveRing (0 : k)) (ClosedFunctionField k) := by
  apply double_cover_hom_ext (branchPolynomial (0 : k))
  · intro a
    simp [evaluateDoubleCover, evalPoint, doubleCoverMap, scalar,
      closedConstants, constantMap]
  · simp [evaluateDoubleCover, evalPoint, doubleCoverMap, xcoord, closedX, fibreX]
  · simp [evaluateDoubleCover, evalPoint, doubleCoverMap, ycoord, closedY, fibreY]

theorem closed_curve_image_mem (z : CurveRing (0 : k)) :
    algebraMap (CurveRing (0 : k)) (ClosedFunctionField k) z ∈ closedOpen k := by
  rw [← closed_evaluation_eq k]
  change (z.re.map (closedConstants k)).eval (closedX k) +
    (z.im.map (closedConstants k)).eval (closedX k) * closedY k ∈ closedOpen k
  exact (closedOpen k).add_mem
    (polynomial_mem (closedConstants k) (closedX k) (closedY k) z.re)
    ((closedOpen k).mul_mem
      (polynomial_mem (closedConstants k) (closedX k) (closedY k) z.im)
      (ordinate_mem (closedConstants k) (closedX k) (closedY k)))

/-- The original coordinate ring maps into its actual ordinate-inverted subring. -/
def closedCurveMap : CurveRing (0 : k) →+* closedOpen k :=
  (algebraMap (CurveRing (0 : k)) (ClosedFunctionField k)).codRestrict
    (closedOpen k) (closed_curve_image_mem k)

theorem closed_curve_map_injective : Function.Injective (closedCurveMap k) := by
  intro z w equal
  apply IsFractionRing.injective (CurveRing (0 : k)) (ClosedFunctionField k)
  exact congrArg (fun a : closedOpen k => (a : ClosedFunctionField k)) equal

instance closedCurveAlgebra : Algebra (CurveRing (0 : k)) (closedOpen k) :=
  (closedCurveMap k).toAlgebra

/-- The localization instance uses the actual inclusion of the original curve. -/
instance closedOpenLocalization :
    IsLocalization.Away (fibreY (0 : k)) (closedOpen k) := by
  let A := Localization.Away (fibreY (0 : k))
  letI : Algebra k (ClosedFunctionField k) := (closedConstants k).toAlgebra
  have transcendental : Transcendental k (closedX k) :=
    fraction_abscissa_transcendental (F := ClosedFunctionField k)
      (branchPolynomial (0 : k))
  have polynomial_injective :
      Function.Injective (fun P : k[X] =>
        (P.map (closedConstants k)).eval (closedX k)) := by
    simpa only [Polynomial.eval_map_algebraMap] using
      (transcendental_iff_injective.mp transcendental)
  obtain ⟨e, respects⟩ := common_open_localization
    (A := A) (closedConstants k) (branchPolynomial (0 : k))
    (closedX k) (closedY k) (closed_evaluation_equation k) (closed_y_ne_zero k)
    polynomial_injective
  let compatible : A ≃ₐ[CurveRing (0 : k)] closedOpen k :=
    { e with
      commutes' := by
        intro z
        apply Subtype.ext
        exact (respects z).trans (RingHom.congr_fun (closed_evaluation_eq k) z) }
  exact IsLocalization.isLocalization_of_algEquiv
    (Submonoid.powers (fibreY (0 : k))) compatible

variable [CharP k 5] [IsAlgClosed k]

instance closedOpenDedekind : IsDedekindDomain (closedOpen k) := by
  haveI := geometric_curve_dedekind (0 : k)
  have nonzero : fibreY (0 : k) ≠ 0 := by
    simpa using fibreY_ne_constant (0 : k) (0 : k)
  apply IsLocalization.isDedekindDomain (CurveRing (0 : k))
    (M := Submonoid.powers (fibreY (0 : k))) ?_ (closedOpen k)
  rintro z ⟨n, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n nonzero)

/-- Every class of the actual common open extends a class of the closed affine model. -/
theorem closed_class_extension_surjective :
    Function.Surjective (classMap (closedCurveMap k) (closed_curve_map_injective k)) := by
  haveI := geometric_curve_dedekind (0 : k)
  haveI : Module.IsTorsionFree (CurveRing (0 : k)) (closedOpen k) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (closed_curve_map_injective k)
  exact LocalizedTorsion.extension_surjective (CurveRing (0 : k)) (closedOpen k)
    (Submonoid.powers (fibreY (0 : k)))

#print axioms closed_curve_image_mem
#print axioms closed_curve_map_injective
#print axioms closedOpenLocalization
#print axioms closedOpenDedekind
#print axioms closed_class_extension_surjective

end
end BealCM.FiveFibre.CommonOpen
