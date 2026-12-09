import FiveLocalizationKernelSquare
import FiveGenericOddDedekind
import FiveHorizontalConjugatePair

open Polynomial
open scoped BigOperators nonZeroDivisors
namespace BealCM.FiveFibre.LocalizedTorsion
noncomputable section
open IntegralTower GeometricOdd FormalPicard

/-- Every prime removed by inverting the ordinate is a branch-point
ideal. The conjugate-pair identity makes its square principal. -/
theorem prime_containing_ordinate_square {k : Type*} [Field k] [IsAlgClosed k]
    (P : k[X]) [IsDedekindDomain (doubleCover P)]
    (simple : ∀ u : k, P.eval u = 0 → P.derivative.eval u ≠ 0)
    (M : Ideal (doubleCover P)) (prime : M.IsPrime) (nonzero : M ≠ ⊥)
    (ordinate : ycoord P ∈ M) : (M ^ 2).IsPrincipal := by
  haveI : M.IsMaximal := prime.isMaximal nonzero
  obtain ⟨u, v, relation, equation⟩ := maximal_is_point P M
  have vzero : v = 0 := by
    rw [equation, point_kernel P u v relation] at ordinate
    change evalPoint P u v relation (ycoord P) = 0 at ordinate
    simpa [evalPoint, ycoord] using ordinate
  subst v
  have root : P.eval u = 0 := by simpa using relation.symm
  have pair := horizontal_pair_on_model P u 0 relation
    (isUnit_iff_ne_zero.mpr (simple u root))
  refine ⟨xcoord P - scalar P u, ?_⟩
  rw [equation]
  simpa [pointIdeal, xcoord, ycoord, scalar, pow_two, map_sub] using pair

/-- The localization at the ordinate has an actual exponent-two class
group kernel on a smooth geometric odd curve. -/
theorem odd_curve_kernel_square {k : Type*} [Field k] [IsAlgClosed k]
    (P : k[X]) [IsDedekindDomain (doubleCover P)]
    (simple : ∀ u : k, P.eval u = 0 → P.derivative.eval u ≠ 0)
    (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra (doubleCover P) S]
    [Module.IsTorsionFree (doubleCover P) S] [IsLocalization.Away (ycoord P) S]
    (x : ClassGroup (doubleCover P))
    (zero : ClassGroup.extendedHom (doubleCover P) S x = 1) : x ^ 2 = 1 :=
  localization_kernel_square (ycoord P) (prime_containing_ordinate_square P simple) x zero

/-- A homomorphism with exponent-two kernel is injective on odd torsion.
The kernel property itself suffices without choosing generators. -/
theorem odd_torsion_injective_of_kernel_square {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (kernel : ∀ x : G, f x = 1 → x ^ 2 = 1)
    (m : ℕ) (odd : Odd m) :
    Function.Injective (fun x : {x : G // x ^ m = 1} => f x.val) := by
  intro x y equality
  let z : G := x.val / y.val
  have mapped : f z = 1 := by
    dsimp [z]
    rw [map_div, equality, div_self]
  have square : z ^ 2 = 1 := kernel z mapped
  have torsion : z ^ m = 1 := by
    dsimp [z]
    rw [div_pow, x.property, y.property, div_self]
  obtain ⟨n, hn⟩ := odd
  have exponent : m = 2 * n + 1 := by omega
  have trivial : z = 1 := by
    calc
      z = (z ^ 2) ^ n * z := by rw [square]; simp
      _ = z ^ (2 * n + 1) := by rw [pow_add, pow_mul, pow_one]
      _ = 1 := by rw [← exponent]; exact torsion
  exact Subtype.ext (div_eq_one.mp trivial)

/-- Removing the branch points preserves every odd-order torsion class
injectively on the actual affine class group. -/
theorem odd_curve_torsion_injective {k : Type*} [Field k] [IsAlgClosed k]
    (P : k[X]) [IsDedekindDomain (doubleCover P)]
    (simple : ∀ u : k, P.eval u = 0 → P.derivative.eval u ≠ 0)
    (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra (doubleCover P) S]
    [Module.IsTorsionFree (doubleCover P) S] [IsLocalization.Away (ycoord P) S]
    (m : ℕ) (odd : Odd m) :
    Function.Injective (fun x : {x : ClassGroup (doubleCover P) // x ^ m = 1} =>
      ClassGroup.extendedHom (doubleCover P) S x.val) :=
  odd_torsion_injective_of_kernel_square (ClassGroup.extendedHom (doubleCover P) S)
    (odd_curve_kernel_square P simple S) m odd

/-- Distinct branch parameters supply the derivative condition used
by the localization theorem in both generic and special fibres. -/
theorem split_quintic_simple {k : Type*} [Field k] (E : Fin 5 → k)
    (injective : Function.Injective E) :
    ∀ u : k, (∏ j : Fin 5, X - C (E j)).eval u = 0 →
      (∏ j : Fin 5, X - C (E j)).derivative.eval u ≠ 0 := by
  classical
  intro u root
  have product : (∏ j : Fin 5, u - E j) = 0 := by
    simpa [eval_prod] using root
  obtain ⟨j, _, equal⟩ := Finset.prod_eq_zero_iff.mp product
  obtain rfl := sub_eq_zero.mp equal
  let B : k[X] := ∏ i ∈ Finset.univ.erase j, X - C (E i)
  have factor : (∏ i : Fin 5, X - C (E i)) = (X - C (E j)) * B :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  have nonzero : B.eval (E j) ≠ 0 := by
    simp only [B, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr
      (fun i hi => sub_ne_zero.mpr (fun equal =>
        (Finset.mem_erase.mp hi).1 (injective equal).symm))
  rw [factor]
  simpa [derivative_mul] using nonzero

#print axioms prime_containing_ordinate_square
#print axioms odd_curve_kernel_square
#print axioms odd_torsion_injective_of_kernel_square
#print axioms odd_curve_torsion_injective
#print axioms split_quintic_simple
end
end BealCM.FiveFibre.LocalizedTorsion
