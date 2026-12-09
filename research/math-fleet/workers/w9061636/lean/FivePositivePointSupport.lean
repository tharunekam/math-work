import FiveSourcePointLocalization
import FiveFractionalPlaceAdic
import FiveRegularPointPullback
import FiveOverringPrimeExistence

open Polynomial IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

/-- Every positive regular point-pullback place is regular on the
actual source-point localization, including all its denominators. -/
theorem positive_point_source_localization_regular
    {k R L A : Type*} [Field k] [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L] [CommRing A]
    (P : k[X]) (u v : k) (point : v ^ 2 = P.eval u)
    [(pointIdeal P u v).IsPrime]
    [Algebra (doubleCover P) A]
    [IsLocalization (pointIdeal P u v).primeCompl A]
    (coefficientMap : k →+* R)
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (coefficients : ∀ c : k, j (scalar P c) = algebraMap R L (coefficientMap c))
    (f : A →+* L)
    (compatible : f.comp (algebraMap (doubleCover P) A) = j)
    (p : HeightOneSpectrum R)
    (regular : 0 ≤ fractionalPlace p (j (xcoord P)))
    (positive : 0 < FractionalIdeal.count L p
      (normalizedPointPullback (R := R) (j (xcoord P)) (j (ycoord P))
        (j (scalar P u)) (j (scalar P v)))) :
    ∀ a : A, f a ∈ HeightOneSpectrum.valuationSubringAtPrime L p := by
  have units (c : k) (nonzero : c ≠ 0) :
      fractionalPlace p (j (scalar P c)) = 0 := by
    rw [coefficients]
    exact fractionalPlace_unit p (coefficientMap c)
      ((isUnit_iff_ne_zero.mpr nonzero).map coefficientMap)
  have regular_functions := curve_regular_function_values P
    (fractionalPlace p) j units regular
  have regular_adic (a : doubleCover P) : p.valuation L (j a) ≤ 1 :=
    (fractionalPlace_nonnegative_iff_adic p (j a)).mp (regular_functions a)
  have differences := embedded_coordinate_differences_nonzero P j injective u v
  have zero_differences := embedded_coordinate_differences_nonzero P j injective 0 0
  have nonzero_x : j (xcoord P) ≠ 0 := by
    simpa only [map_zero, sub_zero] using zero_differences.1
  have nonzero_y : j (ycoord P) ≠ 0 := by
    simpa only [map_zero, sub_zero] using zero_differences.2
  have boundary : FractionalIdeal.count L p
      (infinityPullback (R := R) (j (xcoord P)) (j (ycoord P))) = 0 :=
    infinityPullback_regular_count p _ _ nonzero_x nonzero_y
      (regular_functions (xcoord P)) (regular_functions (ycoord P))
  rw [normalized_point_regular_count p _ _ _ _ differences.1 differences.2 boundary] at positive
  have positive_x : p.valuation L (j (xcoord P - scalar P u)) < 1 := by
    rw [map_sub]
    exact (adic_lt_one_iff_positive_principal_count p _ differences.1).mpr
      (lt_of_lt_of_le positive (min_le_left _ _))
  have positive_y : p.valuation L (j (ycoord P - scalar P v)) < 1 := by
    rw [map_sub]
    exact (adic_lt_one_iff_positive_principal_count p _ differences.2).mpr
      (lt_of_lt_of_le positive (min_le_right _ _))
  have local_values := source_point_localization_values P u v point
    (p.valuation L) j f compatible regular_adic positive_x positive_y
  intro a
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  exact local_values a

/-- Consequently every positive regular global pullback prime has
a genuine prime above it in the actual source-local normalization. -/
theorem positive_point_normalization_prime
    {k R L A : Type*} [Field k] [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L] [CommRing A]
    [Algebra A L] [IsDedekindDomain (integralClosure A L)]
    [Algebra R (integralClosure A L)] [IsScalarTower R (integralClosure A L) L]
    (P : k[X]) (u v : k) (point : v ^ 2 = P.eval u)
    [(pointIdeal P u v).IsPrime]
    [Algebra (doubleCover P) A]
    [IsLocalization (pointIdeal P u v).primeCompl A]
    (coefficientMap : k →+* R)
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (coefficients : ∀ c : k, j (scalar P c) = algebraMap R L (coefficientMap c))
    (compatible : (algebraMap A L).comp (algebraMap (doubleCover P) A) = j)
    (p : HeightOneSpectrum R)
    (regular : 0 ≤ fractionalPlace p (j (xcoord P)))
    (positive : 0 < FractionalIdeal.count L p
      (normalizedPointPullback (R := R) (j (xcoord P)) (j (ycoord P))
        (j (scalar P u)) (j (scalar P v)))) :
    ∃ q : HeightOneSpectrum (integralClosure A L), q.asIdeal.under R = p.asIdeal := by
  apply normalization_prime_exists_of_regular_source p
  exact positive_point_source_localization_regular P u v point coefficientMap
    j injective coefficients (algebraMap A L) compatible p regular positive

#print axioms positive_point_source_localization_regular
#print axioms positive_point_normalization_prime

end
end BealCM.FiveFibre.ProjectiveCorrespondence
