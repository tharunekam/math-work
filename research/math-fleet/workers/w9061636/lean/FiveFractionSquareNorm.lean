import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing

open scoped nonZeroDivisors

namespace BealCM.RealCorrespondence
noncomputable section

/-- A square in the fraction field of an integrally closed domain
whose square lies in the domain has a square root in that domain. -/
theorem fraction_square_reflects
    {R F : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (a : R) (x : F) (square : x ^ 2 = algebraMap R F a) :
    ∃ r : R, r ^ 2 = a := by
  obtain ⟨r, image⟩ :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := R) (K := F)
      (x := x) (n := 2) (by decide)
      (by rw [square]; exact isIntegral_algebraMap)
  refine ⟨r, ?_⟩
  apply IsFractionRing.injective R F
  rw [map_pow, image, square]

/-- A square in the actual quadratic function field forces the
quadratic norm of its integral target to be a square in the base
domain. Clearing a genuine fraction representation supplies the norm
relation before integral closedness is applied. -/
theorem quadratic_fraction_square_norm
    {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (a b : R) [IsDomain (QuadraticAlgebra R a b)]
    {F : Type*} [Field F] [Algebra (QuadraticAlgebra R a b) F]
    [IsFractionRing (QuadraticAlgebra R a b) F]
    (z : QuadraticAlgebra R a b) (x : F)
    (square : x ^ 2 = algebraMap (QuadraticAlgebra R a b) F z) :
    ∃ r : R, r ^ 2 = QuadraticAlgebra.norm z := by
  let Q := QuadraticAlgebra R a b
  let j := algebraMap Q F
  obtain ⟨u, v, regular, representation⟩ := IsFractionRing.div_surjective Q x
  have denominator : j v ≠ 0 := by
    intro zero
    apply nonZeroDivisors.ne_zero regular
    apply IsFractionRing.injective Q F
    simpa only [map_zero] using zero
  have integral_relation : u ^ 2 = z * v ^ 2 := by
    apply IsFractionRing.injective Q F
    simp only [map_pow, map_mul]
    apply (div_eq_iff (pow_ne_zero 2 denominator)).mp
    simpa only [← representation, div_pow] using square
  have norm_relation :
      QuadraticAlgebra.norm u ^ 2 =
        QuadraticAlgebra.norm z * QuadraticAlgebra.norm v ^ 2 := by
    simpa only [map_pow, map_mul] using congrArg QuadraticAlgebra.norm integral_relation
  have norm_nonzero : QuadraticAlgebra.norm v ≠ 0 :=
    nonZeroDivisors.ne_zero (QuadraticAlgebra.norm_mem_nonZeroDivisors_iff.mpr regular)
  let K := FractionRing R
  let k := algebraMap R K
  have norm_denominator : k (QuadraticAlgebra.norm v) ≠ 0 := by
    intro zero
    apply norm_nonzero
    apply IsFractionRing.injective R K
    simpa only [map_zero] using zero
  have fraction_square :
      (k (QuadraticAlgebra.norm u) / k (QuadraticAlgebra.norm v)) ^ 2 =
        k (QuadraticAlgebra.norm z) := by
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 2 norm_denominator)).mpr
    simpa only [map_pow, map_mul] using congrArg k norm_relation
  exact fraction_square_reflects (QuadraticAlgebra.norm z)
    (k (QuadraticAlgebra.norm u) / k (QuadraticAlgebra.norm v)) fraction_square

#print axioms fraction_square_reflects
#print axioms quadratic_fraction_square_norm

end
end BealCM.RealCorrespondence
