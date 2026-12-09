import FiveCurveNormalDescent

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- The five prime-field residues are all distinct and give the exact
branch factorization of the registered characteristic-five fibre. -/
theorem characteristic_five_branch_data (k : Type*) [Field k] [CharP k 5] :
    (2 : k) ≠ 0 ∧
      Function.Injective (fun j : Fin 5 => (j.val : k)) ∧
      (X : k[X]) ^ 5 - X = ∏ j : Fin 5, X - C (j.val : k) := by
  have two : (2 : k) ≠ 0 := by
    intro zero
    have five : (5 : k) = 0 := CharP.cast_eq_zero k 5
    have one : (1 : k) = 0 := by linear_combination five - 2 * zero
    exact one_ne_zero one
  have distinct : Function.Injective (fun j : Fin 5 => (j.val : k)) := by
    intro i j equation
    have equal : (i.val : ZMod 5) = (j.val : ZMod 5) := by
      apply ZMod.castHom_injective k
      simpa using equation
    apply Fin.ext
    have values := congrArg ZMod.val equal
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt] using values
  refine ⟨two, distinct, ?_⟩
  have expansion :
      (∏ j : Fin 5, (X : k[X]) - C (j.val : k)) =
      X ^ 5 - X + 5 * (-2 * X ^ 4 + 7 * X ^ 3 - 10 * X ^ 2 + 5 * X) := by
    norm_num [Fin.prod_univ_succ]
    ring
  have five : (5 : k[X]) = 0 := CharP.cast_eq_zero k[X] 5
  rw [five, zero_mul, add_zero] at expansion
  exact expansion.symm

/-- The registered closed affine curve is Dedekind over its actual
residue field, including finite extensions of the prime field. -/
theorem characteristic_five_curve_dedekind (k : Type*) [Field k] [CharP k 5] :
    IsDedekindDomain (doubleCover ((X : k[X]) ^ 5 - X)) := by
  obtain ⟨two, distinct, factor⟩ := characteristic_five_branch_data k
  rw [factor]
  exact split_odd_dedekind_over_field two _ distinct

#print axioms characteristic_five_branch_data
#print axioms characteristic_five_curve_dedekind
end
end BealCM.FiveFibre.GeometricOdd
