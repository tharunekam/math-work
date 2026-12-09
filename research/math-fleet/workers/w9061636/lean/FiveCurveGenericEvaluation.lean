import FiveRealCorrespondenceTranscendence
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.FractionRing

open Polynomial

namespace BealCM.RealCorrespondence
open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd
noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Evaluation on an extension-field point, using the existing
coefficient base change and double-cover evaluation maps. -/
def curveEvaluation (P : K[X]) (u v : F) (point : v ^ 2 = aeval u P) :
    doubleCover P →+* F :=
  (evalPoint (P.map (algebraMap K F)) u v (by simpa using point)).comp
    (doubleCoverMap (algebraMap K F) P (P.map (algebraMap K F)) rfl)

@[simp]
theorem curveEvaluation_polynomial (P : K[X]) (u v : F)
    (point : v ^ 2 = aeval u P) (Q : K[X]) :
    curveEvaluation P u v point (algebraMap K[X] (doubleCover P) Q) =
      aeval u Q := by
  simp [curveEvaluation, evalPoint, doubleCoverMap]

@[simp]
theorem curveEvaluation_scalar (P : K[X]) (u v : F)
    (point : v ^ 2 = aeval u P) (c : K) :
    curveEvaluation P u v point (scalar P c) = algebraMap K F c := by
  change curveEvaluation P u v point (algebraMap K[X] (doubleCover P) (C c)) = _
  rw [curveEvaluation_polynomial, aeval_C]

@[simp]
theorem curveEvaluation_xcoord (P : K[X]) (u v : F)
    (point : v ^ 2 = aeval u P) :
    curveEvaluation P u v point (xcoord P) = u := by
  change curveEvaluation P u v point (algebraMap K[X] (doubleCover P) X) = _
  rw [curveEvaluation_polynomial, aeval_X]

@[simp]
theorem curveEvaluation_ycoord (P : K[X]) (u v : F)
    (point : v ^ 2 = aeval u P) :
    curveEvaluation P u v point (ycoord P) = v := by
  simp [curveEvaluation, evalPoint, doubleCoverMap, ycoord]

/-- Transcendence makes polynomial evaluation injective. The actual
finite quadratic coordinate algebra then has zero evaluation kernel. -/
theorem curveEvaluation_injective (P : K[X]) [IsDomain (doubleCover P)]
    (u v : F) (point : v ^ 2 = aeval u P)
    (transcendental : Transcendental K u) :
    Function.Injective (curveEvaluation P u v point) := by
  apply (RingHom.injective_iff_ker_eq_bot _).2
  have kernel :
      (RingHom.ker (curveEvaluation P u v point)).comap
          (algebraMap K[X] (doubleCover P)) =
        RingHom.ker (aeval u : K[X] →ₐ[K] F) := by
    ext Q
    simp only [Ideal.mem_comap, RingHom.mem_ker, curveEvaluation_polynomial]
  exact Ideal.eq_bot_of_comap_eq_bot
    (kernel.trans (transcendental_iff_ker_eq_bot.mp transcendental))

/-- The induced map of actual function fields. -/
def curveFunctionMap (P : K[X]) [IsDomain (doubleCover P)]
    (u v : F) (point : v ^ 2 = aeval u P)
    (transcendental : Transcendental K u) :
    FractionRing (doubleCover P) →+* F :=
  IsFractionRing.lift (curveEvaluation_injective P u v point transcendental)

@[simp]
theorem curveFunctionMap_coordinate (P : K[X]) [IsDomain (doubleCover P)]
    (u v : F) (point : v ^ 2 = aeval u P)
    (transcendental : Transcendental K u) (a : doubleCover P) :
    curveFunctionMap P u v point transcendental
      (algebraMap (doubleCover P) (FractionRing (doubleCover P)) a) =
        curveEvaluation P u v point a := by
  simp [curveFunctionMap]

theorem curveFunctionMap_injective (P : K[X]) [IsDomain (doubleCover P)]
    (u v : F) (point : v ^ 2 = aeval u P)
    (transcendental : Transcendental K u) :
    Function.Injective (curveFunctionMap P u v point transcendental) :=
  (curveFunctionMap P u v point transcendental).injective

#print axioms curveEvaluation_polynomial
#print axioms curveEvaluation_scalar
#print axioms curveEvaluation_xcoord
#print axioms curveEvaluation_ycoord
#print axioms curveEvaluation_injective
#print axioms curveFunctionMap_coordinate
#print axioms curveFunctionMap_injective

end
end BealCM.RealCorrespondence
