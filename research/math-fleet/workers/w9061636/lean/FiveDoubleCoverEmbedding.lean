import FiveGenericOddPoints
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.FractionRing

open Polynomial
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- Evaluation of the actual quadratic coordinate algebra in an arbitrary
coefficient extension. -/
def evaluateDoubleCover {R F : Type*} [CommRing R] [CommRing F]
    (f : R →+* F) (P : R[X]) (x y : F) (equation : y ^ 2 = (P.map f).eval x) :
    doubleCover P →+* F :=
  (evalPoint (P.map f) x y equation).comp (doubleCoverMap f P (P.map f) rfl)

theorem evaluate_double_cover_polynomial {R F : Type*} [CommRing R] [CommRing F]
    (f : R →+* F) (P : R[X]) (x y : F) (equation : y ^ 2 = (P.map f).eval x)
    (Q : R[X]) :
    evaluateDoubleCover f P x y equation (algebraMap R[X] (doubleCover P) Q) =
      (Q.map f).eval x := by
  simp [evaluateDoubleCover, evalPoint, doubleCoverMap]

/-- A transcendental abscissa gives an injective map on the whole
quadratic curve ring. The norm reduces the kernel question to polynomials. -/
theorem evaluate_double_cover_injective {R F : Type*}
    [CommRing R] [CommRing F] (f : R →+* F) (P : R[X])
    [IsDomain (doubleCover P)] (x y : F)
    (equation : y ^ 2 = (P.map f).eval x)
    (polynomial_injective : Function.Injective (fun Q : R[X] => (Q.map f).eval x)) :
    Function.Injective (evaluateDoubleCover f P x y equation) := by
  let g := evaluateDoubleCover f P x y equation
  have kernel (z : doubleCover P) (hz : g z = 0) : z = 0 := by
    have zero :
        ((QuadraticAlgebra.norm z).map f).eval x = 0 := by
      rw [← evaluate_double_cover_polynomial f P x y equation,
        QuadraticAlgebra.algebraMap_norm_eq_mul_star]
      change g (z * star z) = 0
      rw [map_mul, hz, zero_mul]
    have norm_zero : QuadraticAlgebra.norm z = 0 :=
      polynomial_injective (by simpa using zero)
    have product : z * star z = 0 := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, norm_zero, map_zero]
    rcases mul_eq_zero.mp product with h | h
    · exact h
    · simpa using congrArg star h
  intro z w h
  change g z = g w at h
  exact sub_eq_zero.mp (kernel (z - w) (by rw [_root_.map_sub, h, sub_self]))

/-- Constants in the actual fraction field of the curve. -/
def curveConstants {R F : Type*} [CommRing R] [CommRing F]
    (P : R[X]) [Algebra (doubleCover P) F] : R →+* F :=
  (algebraMap (doubleCover P) F).comp (scalar P)

theorem fraction_abscissa_transcendental {R F : Type*}
    [CommRing R] [Field F] (P : R[X]) [IsDomain (doubleCover P)]
    [Algebra (doubleCover P) F] [IsFractionRing (doubleCover P) F] :
    letI : Algebra R F := (curveConstants (F := F) P).toAlgebra
    Transcendental R (algebraMap (doubleCover P) F (xcoord P)) := by
  let g := algebraMap (doubleCover P) F
  let : Algebra R F := (curveConstants (F := F) P).toAlgebra
  have equality :
      (aeval (g (xcoord P)) : R[X] →ₐ[R] F).toRingHom =
        g.comp (algebraMap R[X] (doubleCover P)) := by
    apply Polynomial.ringHom_ext
    · intro r
      calc
        aeval (g (xcoord P)) (C r) = algebraMap R F r := Polynomial.aeval_C _ _
        _ = g ((algebraMap R[X] (doubleCover P)) (C r)) := rfl
    · simp [xcoord]
  apply transcendental_iff_injective.mpr
  change Function.Injective (aeval (g (xcoord P)) : R[X] →ₐ[R] F).toRingHom
  rw [equality]
  apply (IsFractionRing.injective (doubleCover P) F).comp
  intro Q U h
  exact congrArg QuadraticAlgebra.re h

/-- Reciprocal pointed coordinates remain transcendental. This is the
polynomial injectivity needed for the monic odd chart's actual embedding. -/
theorem reciprocal_abscissa_transcendental {K F : Type*} [Field K] [Field F]
    [Algebra K F] (U : F) (r d : K) (transcendental : Transcendental K U)
    (nonzero : d ≠ 0) :
    Transcendental K (algebraMap K F d / (U - algebraMap K F r)) := by
  intro algebraic
  let f := algebraMap K F
  have hd : f d ≠ 0 := (_root_.map_ne_zero f).mpr nonzero
  have recover : f r + f d * (f d / (U - f r))⁻¹ = U := by
    field_simp [hd]
    ring
  apply transcendental
  rw [← recover]
  exact (isAlgebraic_algebraMap (R := K) r).add
    ((isAlgebraic_algebraMap (R := K) d).mul algebraic.inv)

#print axioms evaluate_double_cover_injective
#print axioms fraction_abscissa_transcendental
#print axioms reciprocal_abscissa_transcendental
end
end BealCM.FiveFibre.GeometricOdd
