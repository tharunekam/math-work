import FiveClosedRealModule
import Mathlib.LinearAlgebra.Quotient.Basic

open Polynomial

namespace BealCM.FiveFibre.CommonOpen
noncomputable section

variable (k : Type*) [Field k] [CharP k 5] [IsAlgClosed k]
    (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p)

/-- The actual relations imposing one residual value of the quadratic generator. -/
def closedSplitRelations : Submodule (ZMod p) (closedTorsion k p) :=
  LinearMap.range (closedRealGenerator k p - a • LinearMap.id)

/-- The actual residual quotient at a chosen scalar value of the quadratic generator. -/
abbrev closedSplitModule := closedTorsion k p ⧸ closedSplitRelations k p a

def closedSplitProjection : closedTorsion k p →ₗ[ZMod p] closedSplitModule k p a :=
  (closedSplitRelations k p a).mkQ

theorem closed_split_projection_surjective :
    Function.Surjective (closedSplitProjection k p a) :=
  (closedSplitRelations k p a).mkQ_surjective

theorem closed_split_generator_action (x : closedTorsion k p) :
    closedSplitProjection k p a (closedRealGenerator k p x) =
      a • closedSplitProjection k p a x := by
  apply sub_eq_zero.mp
  rw [← map_smul, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero (closedSplitRelations k p a)).mpr ⟨x, rfl⟩

theorem closed_split_generator_power (exponent : ℕ) (x : closedTorsion k p) :
    closedSplitProjection k p a ((closedRealGenerator k p ^ exponent) x) =
      a ^ exponent • closedSplitProjection k p a x := by
  induction exponent with
  | zero => simp
  | succ exponent previous =>
      simp only [pow_succ', Module.End.mul_apply,
        closed_split_generator_action, previous, mul_smul]

/-- Operators commuting with the actual quadratic generator descend to its scalar quotient. -/
def closedSplitOperator (operator : Module.End (ZMod p) (closedTorsion k p))
    (commuting : closedRealGenerator k p * operator = operator * closedRealGenerator k p) :
    Module.End (ZMod p) (closedSplitModule k p a) :=
  (closedSplitRelations k p a).mapQ (closedSplitRelations k p a) operator
    (InertiaRealTrace.stable_scalar_quotient (closedRealGenerator k p) operator a commuting)

theorem closed_split_operator_projection
    (operator : Module.End (ZMod p) (closedTorsion k p))
    (commuting : closedRealGenerator k p * operator = operator * closedRealGenerator k p)
    (x : closedTorsion k p) :
    closedSplitOperator k p a operator commuting (closedSplitProjection k p a x) =
      closedSplitProjection k p a (operator x) := rfl

def closedSplitWildOperator : Module.End (ZMod p) (closedSplitModule k p a) :=
  closedSplitOperator k p a (closedWildOperator k p) (by
    dsimp only [closedRealGenerator]
    noncomm_ring)

def closedSplitTameOperator (i : k) (square : i ^ 2 = -1) :
    Module.End (ZMod p) (closedSplitModule k p a) :=
  closedSplitOperator k p a (closedTameOperator k p i square)
    (closed_real_generator_commutes k p i square).2

theorem closed_split_wild_norm :
    closedSplitWildOperator k p a ^ 4 + closedSplitWildOperator k p a ^ 3 +
      closedSplitWildOperator k p a ^ 2 + closedSplitWildOperator k p a + 1 = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := closed_split_projection_surjective k p a x
  have norm :
      closedWildOperator k p (closedWildOperator k p
        (closedWildOperator k p (closedWildOperator k p v))) +
      closedWildOperator k p (closedWildOperator k p (closedWildOperator k p v)) +
      closedWildOperator k p (closedWildOperator k p v) +
      closedWildOperator k p v + v = 0 :=
    DFunLike.congr_fun (closed_wild_operator_norm k p) v
  simpa only [map_add, map_zero] using
    congrArg (closedSplitProjection k p a) norm

theorem closed_split_operator_reverse (i : k) (square : i ^ 2 = -1) :
    closedSplitWildOperator k p a * closedSplitTameOperator k p a i square *
      closedSplitWildOperator k p a = closedSplitTameOperator k p a i square := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := closed_split_projection_surjective k p a x
  exact congrArg (closedSplitProjection k p a)
    (DFunLike.congr_fun (closed_torsion_operator_reverse k p i square) v)

theorem closed_split_tame_square (i : k) (square : i ^ 2 = -1) :
    closedSplitTameOperator k p a i square ^ 2 = -1 := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := closed_split_projection_surjective k p a x
  simpa only [map_neg] using congrArg (closedSplitProjection k p a)
    (DFunLike.congr_fun (closed_tame_operator_square k p i square) v)

/-- Evaluation at an actual residual root is the corresponding coefficient character. -/
def closedSplitCharacter (root : a ^ 2 - a - 1 = 0) :
    closedRealCoefficientRing p →ₐ[ZMod p] ZMod p := by
  refine Ideal.Quotient.liftₐ _ (aeval a) ?_
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  change aeval a (BealCM.goldenPolynomial (ZMod p)) = 0
  simpa only [BealCM.goldenPolynomial, map_sub, map_pow, map_one, aeval_X] using root

theorem closed_split_character_mk (root : a ^ 2 - a - 1 = 0) (P : (ZMod p)[X]) :
    closedSplitCharacter p a root
        (AdjoinRoot.mk (BealCM.goldenPolynomial (ZMod p)) P) = aeval a P := rfl

/-- The actual projection specializes the full quadratic coefficient action
through the selected residue character. -/
theorem closed_split_coefficient_action (root : a ^ 2 - a - 1 = 0)
    (coefficient : closedRealCoefficientRing p) (x : closedTorsion k p) :
    closedSplitProjection k p a (coefficient • x) =
      closedSplitCharacter p a root coefficient • closedSplitProjection k p a x := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective coefficient
  change closedSplitProjection k p a
      (closedRealAction k p (AdjoinRoot.mk (BealCM.goldenPolynomial (ZMod p)) P) x) = _
  rw [closed_real_action_mk, closed_split_character_mk]
  induction P using Polynomial.induction_on' with
  | add P Q first second =>
      simp only [map_add, LinearMap.add_apply, add_smul, first, second]
  | monomial exponent scalar =>
      simp only [aeval_monomial]
      change closedSplitProjection k p a (scalar • (closedRealGenerator k p ^ exponent) x) =
        (scalar * a ^ exponent) • closedSplitProjection k p a x
      rw [map_smul, closed_split_generator_power, mul_smul]

#print axioms closed_split_projection_surjective
#print axioms closed_split_generator_action
#print axioms closed_split_generator_power
#print axioms closed_split_operator_projection
#print axioms closed_split_wild_norm
#print axioms closed_split_operator_reverse
#print axioms closed_split_tame_square
#print axioms closedSplitCharacter
#print axioms closed_split_character_mk
#print axioms closed_split_coefficient_action

end
end BealCM.FiveFibre.CommonOpen
