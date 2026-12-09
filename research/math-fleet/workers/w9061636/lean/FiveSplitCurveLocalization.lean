import FiveOddCurveLocalization
import FiveIntegralPointIdeals

open Polynomial
open scoped BigOperators nonZeroDivisors
namespace BealCM.FiveFibre.LocalizedTorsion
noncomputable section
open IntegralTower GeometricOdd FormalPicard

/-- With rational split branch sections, a prime containing the ordinate
is one of their explicit point ideals over the original field. -/
theorem split_prime_containing_ordinate_square {k : Type*} [Field k]
    (P : k[X]) (E : Fin 5 → k) (injective : Function.Injective E)
    (factor : P = ∏ j : Fin 5, X - C (E j))
    (M : Ideal (doubleCover P)) (prime : M.IsPrime)
    (ordinate : ycoord P ∈ M) : (M ^ 2).IsPrincipal := by
  classical
  let t : Fin 5 → doubleCover P := fun j => xcoord P - scalar P (E j)
  have square : (ycoord P) ^ 2 = algebraMap k[X] (doubleCover P) P := by
    change (QuadraticAlgebra.omega : doubleCover P) ^ 2 = _
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
    rfl
  have product_mem : (∏ j : Fin 5, t j) ∈ M := by
    have member := M.mul_mem_left (ycoord P) ordinate
    rw [← pow_two, square, factor, map_prod] at member
    simpa only [t, xcoord, scalar, RingHom.comp_apply, map_sub] using member
  obtain ⟨j, member⟩ : ∃ j : Fin 5, t j ∈ M := by
    by_contra! outside
    have avoid (U : Finset (Fin 5)) : (∏ j ∈ U, t j) ∉ M := by
      induction U using Finset.induction_on with
      | empty => simpa using prime.one_notMem
      | @insert j U absent ih =>
        rw [Finset.prod_insert absent]
        exact prime.mul_notMem (outside j) ih
    exact avoid Finset.univ product_mem
  have root : P.eval (E j) = 0 := by
    rw [factor, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have relation : (0 : k) ^ 2 = P.eval (E j) := by simp [root]
  have contained : pointIdeal P (E j) 0 ≤ M := by
    apply sup_le
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      simpa using ordinate
    · exact (Ideal.span_singleton_le_iff_mem _).mpr member
  have equation : pointIdeal P (E j) 0 = M :=
    (point_maximal P (E j) 0 relation).eq_of_le prime.ne_top contained
  have derivative : P.derivative.eval (E j) ≠ 0 := by
    rw [factor]
    apply split_quintic_simple E injective (E j)
    simpa only [factor] using root
  have paired := horizontal_pair_on_model P (E j) 0 relation
    (isUnit_iff_ne_zero.mpr derivative)
  refine ⟨xcoord P - scalar P (E j), ?_⟩
  rw [← equation]
  simpa [pointIdeal, xcoord, ycoord, scalar, pow_two, map_sub] using paired

/-- The actual ordinate-localization kernel is killed by two over every
field where the five simple branch sections are defined. -/
theorem split_curve_kernel_square {k : Type*} [Field k]
    (P : k[X]) [IsDedekindDomain (doubleCover P)]
    (E : Fin 5 → k) (injective : Function.Injective E)
    (factor : P = ∏ j : Fin 5, X - C (E j))
    (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra (doubleCover P) S]
    [Module.IsTorsionFree (doubleCover P) S] [IsLocalization.Away (ycoord P) S]
    (x : ClassGroup (doubleCover P))
    (zero : ClassGroup.extendedHom (doubleCover P) S x = 1) : x ^ 2 = 1 :=
  localization_kernel_square (ycoord P)
    (fun M prime _ ordinate => split_prime_containing_ordinate_square P E injective
      factor M prime ordinate) x zero

/-- An odd-order class is already trivial on the complete affine curve
when its restriction to the common open is trivial. -/
theorem split_curve_odd_class_trivial {k : Type*} [Field k]
    (P : k[X]) [IsDedekindDomain (doubleCover P)]
    (E : Fin 5 → k) (injective : Function.Injective E)
    (factor : P = ∏ j : Fin 5, X - C (E j))
    (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra (doubleCover P) S]
    [Module.IsTorsionFree (doubleCover P) S] [IsLocalization.Away (ycoord P) S]
    (m : ℕ) (odd : Odd m) (x : ClassGroup (doubleCover P))
    (torsion : x ^ m = 1) (zero : ClassGroup.extendedHom (doubleCover P) S x = 1) :
    x = 1 := by
  have square := split_curve_kernel_square P E injective factor S x zero
  obtain ⟨n, hn⟩ := odd
  have exponent : m = 2 * n + 1 := by omega
  calc
    x = (x ^ 2) ^ n * x := by rw [square]; simp
    _ = x ^ (2 * n + 1) := by rw [pow_add, pow_mul, pow_one]
    _ = 1 := by rw [← exponent]; exact torsion

#print axioms split_prime_containing_ordinate_square
#print axioms split_curve_kernel_square
#print axioms split_curve_odd_class_trivial
end
end BealCM.FiveFibre.LocalizedTorsion
