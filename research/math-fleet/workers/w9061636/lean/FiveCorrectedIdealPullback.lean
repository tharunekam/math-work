import FiveCompletePointPullback
import FiveDivisorCharacters

open Polynomial IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

variable {k : Type*} [Field k] [IsAlgClosed k]
variable (P : k[X]) [IsDedekindDomain (doubleCover P)]

theorem prime_coordinates_exist (q : HeightOneSpectrum (doubleCover P)) :
    ∃ c : k × k, c.2 ^ 2 = P.eval c.1 ∧ pointIdeal P c.1 c.2 = q.asIdeal := by
  have : q.asIdeal.IsMaximal := q.isPrime.isMaximal q.ne_bot
  obtain ⟨u, v, point, same⟩ := maximal_is_point P q.asIdeal
  exact ⟨(u, v), point, same.symm⟩

def primeCoordinates (q : HeightOneSpectrum (doubleCover P)) : k × k :=
  Classical.choose (prime_coordinates_exist P q)

theorem prime_coordinates_spec (q : HeightOneSpectrum (doubleCover P)) :
    (primeCoordinates P q).2 ^ 2 = P.eval (primeCoordinates P q).1 ∧
      pointIdeal P (primeCoordinates P q).1 (primeCoordinates P q).2 = q.asIdeal :=
  Classical.choose_spec (prime_coordinates_exist P q)

variable {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]

/-- The image of a prime divisor includes the complete infinity
correction inside the genuine fractional ideals of the normalization. -/
def correctedPrimePullback
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (q : HeightOneSpectrum (doubleCover P)) : (FractionalIdeal R⁰ L)ˣ :=
  Units.mk0
    (normalizedPointPullback (R := R) (j (xcoord P)) (j (ycoord P))
      (j (scalar P (primeCoordinates P q).1)) (j (scalar P (primeCoordinates P q).2)))
    (normalizedPointPullback_nonzero _ _ _ _
      (embedded_coordinate_differences_nonzero P j injective _ _).1)

def correctedIdealPullback
    (j : doubleCover P →+* L) (injective : Function.Injective j) :
    (Ideal (doubleCover P))⁰ →* (FractionalIdeal R⁰ L)ˣ :=
  integralDivisorCharacter (correctedPrimePullback (R := R) P j injective)

theorem corrected_ideal_pullback_prime
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (q : HeightOneSpectrum (doubleCover P)) :
    correctedIdealPullback (R := R) P j injective (nonzeroPrimeIdeal q) =
      correctedPrimePullback (R := R) P j injective q :=
  divisor_character_prime _ q

/-- The constructed multiplicative pullback sends each actual
principal integral divisor to the principal divisor of the same
function under the first field projection. -/
theorem corrected_ideal_pullback_principal
    (coefficientMap : k →+* R)
    (degree : P.natDegree = 5)
    (smooth : ∀ u v : k, v ^ 2 = P.eval u →
      P.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0)
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (coefficients : ∀ a : k, j (scalar P a) = algebraMap R L (coefficientMap a))
    (a : doubleCover P) (nonzero : a ≠ 0) :
    (correctedIdealPullback (R := R) P j injective
      ⟨Ideal.span {a}, mem_nonZeroDivisors_of_ne_zero (by simpa using nonzero)⟩ :
        FractionalIdeal R⁰ L) =
      FractionalIdeal.spanSingleton R⁰ (j a) := by
  classical
  let I : (Ideal (doubleCover P))⁰ :=
    ⟨Ideal.span {a}, mem_nonZeroDivisors_of_ne_zero (by simpa using nonzero)⟩
  obtain ⟨n, q, factors⟩ := finite_prime_factorization I
  let u (i : Fin n) := (primeCoordinates P (q i)).1
  let v (i : Fin n) := (primeCoordinates P (q i)).2
  have principal : (∏ i, pointIdeal P (u i) (v i)) = Ideal.span {a} := by
    calc
      (∏ i, pointIdeal P (u i) (v i)) = ∏ i, (q i).asIdeal := by
        apply Finset.prod_congr rfl
        intro i _
        exact (prime_coordinates_spec P (q i)).2
      _ = Ideal.span {a} := by
        have equality := congrArg (fun J : (Ideal (doubleCover P))⁰ => (J : Ideal (doubleCover P)))
          factors
        simpa [nonzeroPrimeIdeal, I] using equality
  have image :
      (correctedIdealPullback (R := R) P j injective I : FractionalIdeal R⁰ L) =
        ∏ i, normalizedPointPullback (R := R) (j (xcoord P)) (j (ycoord P))
          (j (scalar P (u i))) (j (scalar P (v i))) := by
    rw [← factors, map_prod]
    simp [corrected_ideal_pullback_prime, correctedPrimePullback, u, v]
  rw [show (correctedIdealPullback (R := R) P j injective I : FractionalIdeal R⁰ L) = _
    from image]
  exact complete_principal_point_pullback coefficientMap P degree smooth j injective
    coefficients u v (fun i => (prime_coordinates_spec P (q i)).1) a nonzero principal

#print axioms prime_coordinates_exist
#print axioms prime_coordinates_spec
#print axioms corrected_ideal_pullback_prime
#print axioms corrected_ideal_pullback_principal

end
end BealCM.FiveFibre.ProjectiveCorrespondence
