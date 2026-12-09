import FiveGenericOddPoints
import Mathlib.RingTheory.Localization.Away.Basic

open Polynomial
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- A ring homomorphism from the quadratic model is determined by the
coefficients and the two coordinate functions. -/
theorem double_cover_hom_ext {R S : Type*} [CommRing R] [CommRing S]
    (P : R[X]) (f g : doubleCover P →+* S)
    (coefficients : ∀ r, f (scalar P r) = g (scalar P r))
    (abscissa : f (xcoord P) = g (xcoord P))
    (ordinate : f (ycoord P) = g (ycoord P)) : f = g := by
  have polynomials :
      f.comp (algebraMap R[X] (doubleCover P)) =
        g.comp (algebraMap R[X] (doubleCover P)) := by
    apply Polynomial.ringHom_ext
    · exact coefficients
    · exact abscissa
  have polynomial (Q : R[X]) :
      f (algebraMap R[X] (doubleCover P) Q) =
        g (algebraMap R[X] (doubleCover P) Q) := RingHom.congr_fun polynomials Q
  ext z
  have decomposition : z =
      algebraMap R[X] (doubleCover P) z.re +
        algebraMap R[X] (doubleCover P) z.im * ycoord P := by
    apply QuadraticAlgebra.ext <;>
      simp [ycoord, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  rw [decomposition, map_add, map_add, map_mul, map_mul,
    polynomial, polynomial, ordinate]

/-- The same three families determine maps out of the ordinate
localization, including all inverse-ordinate expressions. -/
theorem localized_hom_ext {R A S : Type*} [CommRing R] [CommRing A] [CommRing S]
    (P : R[X]) [Algebra (doubleCover P) A] [IsLocalization.Away (ycoord P) A]
    (f g : A →+* S)
    (coefficients : ∀ r,
      f (algebraMap (doubleCover P) A (scalar P r)) =
        g (algebraMap (doubleCover P) A (scalar P r)))
    (abscissa : f (algebraMap (doubleCover P) A (xcoord P)) =
      g (algebraMap (doubleCover P) A (xcoord P)))
    (ordinate : f (algebraMap (doubleCover P) A (ycoord P)) =
      g (algebraMap (doubleCover P) A (ycoord P))) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (ycoord P))
  exact double_cover_hom_ext P
    (f.comp (algebraMap (doubleCover P) A))
    (g.comp (algebraMap (doubleCover P) A)) coefficients abscissa ordinate

#print axioms double_cover_hom_ext
#print axioms localized_hom_ext
end
end BealCM.FiveFibre.GeometricOdd
