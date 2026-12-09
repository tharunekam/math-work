import FiveClosedOpenTameSquare
import FiveTorsionIrreducibility
import FiveInertiaRealTrace
import Mathlib.Algebra.Module.ZMod

open scoped BigOperators

namespace BealCM.FiveFibre.CommonOpen
noncomputable section

variable (k : Type*) [Field k] (n : ℕ)

/-- The actual exponent-n torsion of the closed ordinate-open ideal class group,
written additively. -/
abbrev closedTorsion := Additive (powerTorsion (ClassGroup (closedOpen k)) n)

/-- Scalar multiplication is induced by repeated addition of actual torsion classes. -/
instance closedTorsionZModModule : Module (ZMod n) (closedTorsion k n) :=
  AddCommGroup.zmodModule (fun x => by
    apply Additive.ext
    apply Subtype.ext
    exact x.toMul.property)

variable [CharP k 5] [IsAlgClosed k]

/-- Every actual automorphism of the closed open induces its canonical linear torsion action. -/
def closedTorsionAction (action : closedOpen k ≃+* closedOpen k) :
    Module.End (ZMod n) (closedTorsion k n) :=
  ((torsionAction n (classEquiv action).toMonoidHom).toAdditive).toZModLinearMap n

theorem closed_torsion_action_class (action : closedOpen k ≃+* closedOpen k)
    (x : closedTorsion k n) :
    (closedTorsionAction k n action x).toMul.val = classEquiv action x.toMul.val := rfl

theorem closed_torsion_action_identity :
    closedTorsionAction k n (1 : closedOpen k ≃+* closedOpen k) = 1 := by
  apply LinearMap.ext
  intro x
  apply Additive.ext
  apply Subtype.ext
  exact classEquiv_identity x.toMul.val

theorem closed_torsion_action_mul (first second : closedOpen k ≃+* closedOpen k) :
    closedTorsionAction k n (first * second) =
      closedTorsionAction k n first * closedTorsionAction k n second := by
  apply LinearMap.ext
  intro x
  apply Additive.ext
  apply Subtype.ext
  exact classEquiv_mul first second x.toMul.val

theorem closed_torsion_action_pow (action : closedOpen k ≃+* closedOpen k) (exponent : ℕ) :
    closedTorsionAction k n (action ^ exponent) =
      closedTorsionAction k n action ^ exponent := by
  induction exponent with
  | zero => simpa using closed_torsion_action_identity k n
  | succ exponent previous =>
      rw [pow_succ, closed_torsion_action_mul, previous, pow_succ]

/-- The actual reciprocal-chart wild operator on closed torsion. -/
def closedWildOperator : Module.End (ZMod n) (closedTorsion k n) :=
  closedTorsionAction k n (conjugatedWildOpen k)

/-- The actual reciprocal-chart tame operator on closed torsion. -/
def closedTameOperator (i : k) (square : i ^ 2 = -1) :
    Module.End (ZMod n) (closedTorsion k n) :=
  closedTorsionAction k n (conjugatedTameOpen k i square)

/-- The geometric five-translate norm is the cyclotomic polynomial relation
on this concrete torsion module. -/
theorem closed_wild_operator_norm :
    closedWildOperator k n ^ 4 + closedWildOperator k n ^ 3 +
      closedWildOperator k n ^ 2 + closedWildOperator k n + 1 = 0 := by
  apply LinearMap.ext
  intro x
  apply Additive.ext
  apply Subtype.ext
  let D := x.toMul.val
  let action := conjugatedWildOpen k
  change classEquiv action (classEquiv action (classEquiv action (classEquiv action D))) *
    classEquiv action (classEquiv action (classEquiv action D)) *
    classEquiv action (classEquiv action D) * classEquiv action D * D = 1
  have norm := conjugated_open_class_norm k D
  change (∏ index : Fin 5, classEquiv (action ^ index.val) D) = 1 at norm
  simpa [Fin.prod_univ_succ, pow_succ, classEquiv_mul, classEquiv_identity,
    mul_assoc, mul_left_comm, mul_comm] using norm

/-- The actual tame operator reverses the actual wild operator. -/
theorem closed_torsion_operator_reverse (i : k) (square : i ^ 2 = -1) :
    closedWildOperator k n * closedTameOperator k n i square *
      closedWildOperator k n = closedTameOperator k n i square := by
  apply LinearMap.ext
  intro x
  apply Additive.ext
  apply Subtype.ext
  exact conjugated_open_class_reverse k i square x.toMul.val

/-- The square of the actual tame operator is additive negation of torsion classes. -/
theorem closed_tame_operator_square (i : k) (square : i ^ 2 = -1) :
    closedTameOperator k n i square ^ 2 = -1 := by
  apply LinearMap.ext
  intro x
  apply Additive.ext
  apply Subtype.ext
  exact conjugated_open_tame_square k i square x.toMul.val

theorem closed_wild_operator_fifth : closedWildOperator k n ^ 5 = 1 :=
  InertiaRealTrace.fifth_power _ (closed_wild_operator_norm k n)

#print axioms closedTorsionZModModule
#print axioms closed_torsion_action_class
#print axioms closed_torsion_action_identity
#print axioms closed_torsion_action_mul
#print axioms closed_torsion_action_pow
#print axioms closed_wild_operator_norm
#print axioms closed_torsion_operator_reverse
#print axioms closed_tame_operator_square
#print axioms closed_wild_operator_fifth

end
end BealCM.FiveFibre.CommonOpen
