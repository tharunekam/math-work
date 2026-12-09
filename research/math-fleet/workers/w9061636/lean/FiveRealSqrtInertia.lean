import FiveRealCoefficientField
import FiveRegisteredRealCorrespondence

namespace BealCM.FiveFibre.IntegralTower
noncomputable section

/-- The chosen square root of five in the actual cyclotomic coefficient order. -/
def realSqrtFive {R : Type*} [CommRing R] (a : R) : BinaryRing a :=
  2 * (zetaB a + (zetaB a) ^ 4) + 1

theorem real_sqrt_five_square {R : Type*} [CommRing R] (a : R) :
    realSqrtFive a ^ 2 = 5 := by
  let z := zetaB a
  have cyclotomic := congrArg ((kummerMap a).comp (cycloMap a)) (zeta_sum R)
  simp only [map_add, map_pow, map_one, map_zero, RingHom.comp_apply] at cyclotomic
  change z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 at cyclotomic
  have fifth : z ^ 5 = 1 := zetaB_fifth a
  change (2 * (z + z ^ 4) + 1) ^ 2 = 5
  linear_combination 4 * cyclotomic + 4 * (2 + z ^ 3) * fifth

/-- Both original coefficient generators fix this actual square root. -/
theorem real_sqrt_five_fixed {R : Type*} [CommRing R]
    (a i : R) (hi : i ^ 2 = -1) :
    binaryWild a (realSqrtFive a) = realSqrtFive a ∧
      binaryTame a i hi (realSqrtFive a) = realSqrtFive a := by
  obtain ⟨wild, tame⟩ := binary_real_generator_fixed a i hi
  constructor
  · dsimp only [realSqrtFive]
    rw [map_add, map_mul, map_ofNat, map_one, wild]
  · dsimp only [realSqrtFive]
    rw [map_add, map_mul, map_ofNat, map_one, tame]

/-- Actual normal lifts with the registered radical-order restriction
fix the same square root of five after coefficient extension. -/
theorem lifted_real_sqrt_five_fixed
    {R F G : Type*} [CommRing R] [Field F] [Field G]
    (a i : R) (hi : i ^ 2 = -1)
    (f : BinaryRing a →+* F) (g : F →+* G)
    (T Q : F ≃+* F) (liftT liftQ : G ≃+* G)
    (wild : ∀ x, T (f x) = f (binaryWild a x))
    (tame : ∀ x, Q (f x) = f (binaryTame a i hi x))
    (extendT : ∀ x, liftT (g x) = g (T x))
    (extendQ : ∀ x, liftQ (g x) = g (Q x)) :
    let r := g (f (realSqrtFive a))
    r ^ 2 = 5 ∧ liftT r = r ∧ liftQ r = r := by
  obtain ⟨fixedT, fixedQ⟩ := real_sqrt_five_fixed a i hi
  refine ⟨?_, ?_, ?_⟩
  · change g (f (realSqrtFive a)) ^ 2 = 5
    rw [← map_pow, ← map_pow, real_sqrt_five_square, map_ofNat, map_ofNat]
  · change liftT (g (f (realSqrtFive a))) = g (f (realSqrtFive a))
    rw [extendT, wild, fixedT]
  · change liftQ (g (f (realSqrtFive a))) = g (f (realSqrtFive a))
    rw [extendQ, tame, fixedQ]

#print axioms real_sqrt_five_square
#print axioms real_sqrt_five_fixed
#print axioms lifted_real_sqrt_five_fixed

end
end BealCM.FiveFibre.IntegralTower
