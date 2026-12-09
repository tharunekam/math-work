import FiveClosedTorsionModule
import RMCoefficientFields

open Polynomial

namespace BealCM.FiveFibre.CommonOpen
noncomputable section

/-- The actual quadratic coefficient algebra selected by the golden polynomial. -/
abbrev closedRealCoefficientRing (n : ℕ) :=
  AdjoinRoot (BealCM.goldenPolynomial (ZMod n))

variable (k : Type*) [Field k] [CharP k 5] [IsAlgClosed k] (n : ℕ)

/-- The negative wild trace is the generator satisfying the golden polynomial. -/
def closedRealGenerator : Module.End (ZMod n) (closedTorsion k n) :=
  -(closedWildOperator k n + closedWildOperator k n ^ 4)

theorem closed_real_generator_equation :
    closedRealGenerator k n ^ 2 - closedRealGenerator k n - 1 = 0 := by
  dsimp only [closedRealGenerator]
  rw [neg_sq, sub_neg_eq_add]
  exact sub_eq_zero.mpr
    (InertiaRealTrace.trace_polynomial _ (closed_wild_operator_norm k n))

/-- Evaluation at the actual negative wild trace factors through the quadratic coefficient algebra. -/
def closedRealAction :
    closedRealCoefficientRing n →ₐ[ZMod n] Module.End (ZMod n) (closedTorsion k n) := by
  refine Ideal.Quotient.liftₐ _ (aeval (closedRealGenerator k n)) ?_
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  change aeval (closedRealGenerator k n) (BealCM.goldenPolynomial (ZMod n)) = 0
  simpa only [BealCM.goldenPolynomial, map_sub, map_pow, map_one, aeval_X] using
    closed_real_generator_equation k n

theorem closed_real_action_mk (P : (ZMod n)[X]) :
    closedRealAction k n (AdjoinRoot.mk (BealCM.goldenPolynomial (ZMod n)) P) =
      aeval (closedRealGenerator k n) P := rfl

/-- The actual closed torsion group is a module over its quadratic coefficient algebra. -/
instance closedRealModule : Module (closedRealCoefficientRing n) (closedTorsion k n) :=
  Module.compHom _ (closedRealAction k n).toRingHom

instance closedRealScalarTower :
    IsScalarTower (ZMod n) (closedRealCoefficientRing n) (closedTorsion k n) where
  smul_assoc scalar coefficient x := by
    change closedRealAction k n (scalar • coefficient) x =
      scalar • closedRealAction k n coefficient x
    rw [map_smul, LinearMap.smul_apply]

theorem closed_real_root_action (x : closedTorsion k n) :
    AdjoinRoot.root (BealCM.goldenPolynomial (ZMod n)) • x =
      closedRealGenerator k n x := by
  change (aeval (closedRealGenerator k n) X) x = closedRealGenerator k n x
  rw [aeval_X]

theorem closed_real_generator_commutes (i : k) (square : i ^ 2 = -1) :
    closedRealGenerator k n * closedWildOperator k n =
      closedWildOperator k n * closedRealGenerator k n ∧
    closedRealGenerator k n * closedTameOperator k n i square =
      closedTameOperator k n i square * closedRealGenerator k n := by
  obtain ⟨wild, tame⟩ := InertiaRealTrace.trace_commutes
    (closedWildOperator k n) (closedTameOperator k n i square)
    (closed_wild_operator_norm k n) (closed_torsion_operator_reverse k n i square)
  constructor
  · simpa only [closedRealGenerator, neg_mul, mul_neg] using congrArg Neg.neg wild
  · simpa only [closedRealGenerator, neg_mul, mul_neg] using congrArg Neg.neg tame

/-- Commutation with the actual generator gives commutation with every quadratic coefficient. -/
theorem closed_real_action_commutes (operator : Module.End (ZMod n) (closedTorsion k n))
    (commuting : closedRealGenerator k n * operator = operator * closedRealGenerator k n)
    (coefficient : closedRealCoefficientRing n) :
    closedRealAction k n coefficient * operator =
      operator * closedRealAction k n coefficient := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective coefficient
  rw [closed_real_action_mk]
  induction P using Polynomial.induction_on' with
  | add P Q first second =>
      simp only [map_add, add_mul, mul_add, first, second]
  | monomial exponent scalar =>
      rw [aeval_monomial]
      have scalar_commutes :
          Commute (algebraMap (ZMod n) (Module.End (ZMod n) (closedTorsion k n)) scalar)
            operator := Algebra.commutes scalar operator
      have generator_commutes : Commute (closedRealGenerator k n) operator := commuting
      exact (scalar_commutes.mul_left (generator_commutes.pow_left exponent)).eq

/-- The actual commuting operator is linear for the quadratic coefficient action. -/
def closedRealLinearMap (operator : Module.End (ZMod n) (closedTorsion k n))
    (commuting : closedRealGenerator k n * operator = operator * closedRealGenerator k n) :
    Module.End (closedRealCoefficientRing n) (closedTorsion k n) where
  toFun := operator
  map_add' := operator.map_add
  map_smul' coefficient x := by
    change operator (closedRealAction k n coefficient x) =
      closedRealAction k n coefficient (operator x)
    exact (DFunLike.congr_fun
      (closed_real_action_commutes k n operator commuting coefficient) x).symm

def closedRealWildOperator :
    Module.End (closedRealCoefficientRing n) (closedTorsion k n) :=
  closedRealLinearMap k n (closedWildOperator k n) (by
    dsimp only [closedRealGenerator]
    noncomm_ring)

def closedRealTameOperator (i : k) (square : i ^ 2 = -1) :
    Module.End (closedRealCoefficientRing n) (closedTorsion k n) :=
  closedRealLinearMap k n (closedTameOperator k n i square)
    (closed_real_generator_commutes k n i square).2

theorem closed_real_wild_norm :
    closedRealWildOperator k n ^ 4 + closedRealWildOperator k n ^ 3 +
      closedRealWildOperator k n ^ 2 + closedRealWildOperator k n + 1 = 0 := by
  apply LinearMap.ext
  intro x
  exact DFunLike.congr_fun (closed_wild_operator_norm k n) x

theorem closed_real_operator_reverse (i : k) (square : i ^ 2 = -1) :
    closedRealWildOperator k n * closedRealTameOperator k n i square *
      closedRealWildOperator k n = closedRealTameOperator k n i square := by
  apply LinearMap.ext
  intro x
  exact DFunLike.congr_fun (closed_torsion_operator_reverse k n i square) x

theorem closed_real_tame_square (i : k) (square : i ^ 2 = -1) :
    closedRealTameOperator k n i square ^ 2 = -1 := by
  apply LinearMap.ext
  intro x
  exact DFunLike.congr_fun (closed_tame_operator_square k n i square) x

#print axioms closed_real_generator_equation
#print axioms closedRealAction
#print axioms closedRealModule
#print axioms closedRealScalarTower
#print axioms closed_real_action_mk
#print axioms closed_real_root_action
#print axioms closed_real_generator_commutes
#print axioms closed_real_action_commutes
#print axioms closedRealLinearMap
#print axioms closed_real_wild_norm
#print axioms closed_real_operator_reverse
#print axioms closed_real_tame_square

end
end BealCM.FiveFibre.CommonOpen
