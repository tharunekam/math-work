import FiveGenericOddPoints
import Mathlib.RingTheory.Localization.FractionRing

open Polynomial

namespace BealCM.RealCorrespondence
open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd

/-- Constants and the two coordinate functions determine a map out
of the actual double-cover function field. -/
theorem curve_function_hom_ext
    {K L : Type*} [Field K] [Field L]
    (P : K[X]) [IsDomain (doubleCover P)]
    (f g : FractionRing (doubleCover P) →+* L)
    (constants : ∀ c : K,
      f (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P c)) =
      g (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P c)))
    (abscissa :
      f (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (xcoord P)) =
      g (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (xcoord P)))
    (ordinate :
      f (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (ycoord P)) =
      g (algebraMap (doubleCover P) (FractionRing (doubleCover P)) (ycoord P))) :
    f = g := by
  let j := algebraMap (doubleCover P) (FractionRing (doubleCover P))
  let polynomial := algebraMap K[X] (doubleCover P)
  have agreement :
      (f.comp j).comp polynomial = (g.comp j).comp polynomial := by
    apply Polynomial.ringHom_ext
    · intro c
      exact constants c
    · exact abscissa
  have polynomials (Q : K[X]) :
      f (j (polynomial Q)) = g (j (polynomial Q)) :=
    RingHom.congr_fun agreement Q
  apply IsFractionRing.ringHom_ext (A := doubleCover P)
  intro a
  change f (j a) = g (j a)
  have ordinate_agreement : f (j (ycoord P)) = g (j (ycoord P)) := ordinate
  have decomposition :
      a = polynomial a.re + polynomial a.im * ycoord P := by
    apply QuadraticAlgebra.ext <;>
      simp [polynomial, ycoord, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  rw [decomposition]
  simp only [_root_.map_add, _root_.map_mul, polynomials, ordinate_agreement]

#print axioms curve_function_hom_ext

end BealCM.RealCorrespondence
