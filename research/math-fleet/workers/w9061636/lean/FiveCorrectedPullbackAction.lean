import FiveAffinePointIdeals
import FiveAffineFractionalIdeals

open Polynomial IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence

open IntegralTower GeometricOdd
noncomputable section

variable {k : Type*} [Field k] [IsAlgClosed k]
variable (P : k[X]) [IsDedekindDomain (doubleCover P)]
variable {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
variable (coefficientMap : k →+* R)
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (coefficients : ∀ c, j (scalar P c) = algebraMap R L (coefficientMap c))
variable (alpha : doubleCover P ≃+* doubleCover P) (sigma : k ≃+* k)
    (beta : R ≃+* R) (Gamma : L ≃+* L)
    (field_square : ∀ r, Gamma (algebraMap R L r) = algebraMap R L (beta r))
    (projection : ∀ z, Gamma (j z) = j (alpha z))
    (coefficient_action : ∀ c, alpha (scalar P c) = scalar P (sigma c))
variable (a b d : k) (nonzeroB : b ≠ 0) (nonzeroD : d ≠ 0)
    (abscissa : alpha (xcoord P) = scalar P a + scalar P b * xcoord P)
    (ordinate : alpha (ycoord P) = scalar P d * ycoord P)

/-- The complete pullback of each actual prime divisor commutes with
the fixed-infinity semilinear action, including its infinity correction. -/
theorem corrected_prime_pullback_semilinear
    (q : HeightOneSpectrum (doubleCover P)) :
    Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv L L beta).toMulEquiv
        (correctedPrimePullback (R := R) P j injective q) =
      correctedPrimePullback (R := R) P j injective
        ((HeightOneSpectrum.equivOfRingEquiv alpha) q) := by
  apply Units.ext
  change FractionalIdeal.ringEquivOfRingEquiv L L beta
      (normalizedPointPullback (R := R) (j (xcoord P)) (j (ycoord P))
        (j (scalar P (primeCoordinates P q).1)) (j (scalar P (primeCoordinates P q).2))) =
    normalizedPointPullback (R := R) (j (xcoord P)) (j (ycoord P))
      (j (scalar P (primeCoordinates P ((HeightOneSpectrum.equivOfRingEquiv alpha) q)).1))
      (j (scalar P (primeCoordinates P ((HeightOneSpectrum.equivOfRingEquiv alpha) q)).2))
  rw [normalized_point_pullback_semilinear beta Gamma field_square]
  simp only [projection, abscissa, ordinate, coefficient_action, map_add, map_mul,
    coefficients]
  rw [affine_prime_coordinates P alpha sigma coefficient_action a b d nonzeroB
    nonzeroD abscissa ordinate q]
  let u := (primeCoordinates P q).1
  let v := (primeCoordinates P q).2
  let bUnit : Rˣ := Units.map coefficientMap (Units.mk0 b nonzeroB)
  let dUnit : Rˣ := Units.map coefficientMap (Units.mk0 d nonzeroD)
  have bValue : (bUnit : R) = coefficientMap b := rfl
  have dValue : (dUnit : R) = coefficientMap d := rfl
  have bInverse : (↑bUnit⁻¹ : R) = coefficientMap (b⁻¹) := rfl
  have dInverse : (↑dUnit⁻¹ : R) = coefficientMap (d⁻¹) := rfl
  have formula := normalized_point_pullback_affine
    (coefficientMap a) (coefficientMap (sigma u)) (coefficientMap (sigma v))
    bUnit dUnit (j (xcoord P)) (j (ycoord P))
  simp only [bValue, dValue, bInverse, dInverse] at formula
  simpa only [div_eq_mul_inv, map_mul, map_sub] using formula

/-- Multiplicativity and the actual finite prime factorization extend
the prime formula to every nonzero integral divisor. -/
theorem corrected_ideal_pullback_semilinear
    (I : (Ideal (doubleCover P))⁰) :
    Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv L L beta).toMulEquiv
        (correctedIdealPullback (R := R) P j injective I) =
      correctedIdealPullback (R := R) P j injective (integralIdealAction alpha I) := by
  classical
  obtain ⟨n, q, factorization⟩ := finite_prime_factorization I
  rw [← factorization]
  simp only [map_prod, integral_ideal_action_prime, corrected_ideal_pullback_prime]
  apply Finset.prod_congr rfl
  intro i _
  exact corrected_prime_pullback_semilinear P coefficientMap j injective coefficients
    alpha sigma beta Gamma field_square projection coefficient_action a b d
    nonzeroB nonzeroD abscissa ordinate (q i)

#print axioms corrected_prime_pullback_semilinear
#print axioms corrected_ideal_pullback_semilinear

end
end BealCM.FiveFibre.ProjectiveCorrespondence
