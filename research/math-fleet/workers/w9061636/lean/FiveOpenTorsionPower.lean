import FiveOpenHorizontalSpecialization

open Polynomial
open scoped BigOperators nonZeroDivisors
namespace BealCM.FiveFibre.OddPole
noncomputable section
open IntegralTower GeometricOdd LocalizedTorsion

/-- The square of an affine ideal has the required torsion order as soon
as its actual ordinate-open class has that order. -/
theorem split_open_power_square_principal {k S : Type*} [Field k]
    (P : k[X]) [IsDedekindDomain (doubleCover P)]
    [CommRing S] [IsDedekindDomain S] [Algebra (doubleCover P) S]
    [Module.IsTorsionFree (doubleCover P) S] [IsLocalization.Away (ycoord P) S]
    (roots : Fin 5 → k) (distinct : Function.Injective roots)
    (factor : P = ∏ j : Fin 5, X - C (roots j))
    (I : Ideal (doubleCover P)) (nonzero : I ≠ ⊥) (m : ℕ)
    (power : ((I.map (algebraMap (doubleCover P) S)) ^ m).IsPrincipal) :
    ((I ^ 2) ^ m).IsPrincipal := by
  let J : (Ideal (doubleCover P))⁰ :=
    ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr nonzero⟩
  have localized :
      ClassGroup.extendedHom (doubleCover P) S ((ClassGroup.mk0 J) ^ m) = 1 := by
    rw [map_pow, ClassGroup.extendedHom_mk0, ← map_pow]
    exact (ClassGroup.mk0_eq_one_iff
      ((ClassGroup.extendedIdeal (doubleCover P) S J) ^ m).property).mpr power
  have square := split_curve_kernel_square P roots distinct factor S
    ((ClassGroup.mk0 J) ^ m) localized
  apply (ClassGroup.mk0_eq_one_iff ((J ^ 2) ^ m).property).mp
  simpa only [map_pow, pow_mul, Nat.mul_comm] using square

/-- A nonzero ideal in a Dedekind domain is principal when its square
and an odd power are principal. -/
theorem odd_ideal_principal_of_square_and_power {D : Type*}
    [CommRing D] [IsDedekindDomain D]
    (I : Ideal D) (nonzero : I ≠ ⊥) (m : ℕ) (odd : Odd m)
    (square : (I ^ 2).IsPrincipal) (power : (I ^ m).IsPrincipal) :
    I.IsPrincipal := by
  let J : (Ideal D)⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr nonzero⟩
  have square_class : (ClassGroup.mk0 J) ^ 2 = 1 := by
    rw [← map_pow]
    exact (ClassGroup.mk0_eq_one_iff (J ^ 2).property).mpr square
  have power_class : (ClassGroup.mk0 J) ^ m = 1 := by
    rw [← map_pow]
    exact (ClassGroup.mk0_eq_one_iff (J ^ m).property).mpr power
  obtain ⟨n, hn⟩ := odd
  have exponent : m = 2 * n + 1 := by omega
  apply (ClassGroup.mk0_eq_one_iff J.property).mp
  calc
    ClassGroup.mk0 J = ((ClassGroup.mk0 J) ^ 2) ^ n * ClassGroup.mk0 J := by
      rw [square_class]
      simp
    _ = (ClassGroup.mk0 J) ^ (2 * n + 1) := by rw [pow_add, pow_mul, pow_one]
    _ = 1 := by rw [← exponent, power_class]

/-- Squaring an actual horizontal ideal preserves its monic conjugate
projection, with the squared projection polynomial. -/
theorem horizontal_pair_square {R : Type*} [CommRing R]
    (P H : R[X]) (I : Ideal (doubleCover P))
    (pair : I * I.map (starRingEnd (doubleCover P)) =
      Ideal.span {algebraMap R[X] (doubleCover P) H}) :
    (I ^ 2) * (I ^ 2).map (starRingEnd (doubleCover P)) =
      Ideal.span {algebraMap R[X] (doubleCover P) (H ^ 2)} := by
  simpa only [Ideal.map_pow, mul_pow, Ideal.span_singleton_pow, map_pow] using
    congrArg (fun J : Ideal (doubleCover P) => J ^ 2) pair

#print axioms split_open_power_square_principal
#print axioms odd_ideal_principal_of_square_and_power
#print axioms horizontal_pair_square

end
end BealCM.FiveFibre.OddPole
