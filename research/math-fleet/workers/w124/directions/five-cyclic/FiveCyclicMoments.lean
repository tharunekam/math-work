import Std

/-!
For a fixed pair of quotient points in the C5 development, one of its
five label differences is zero on the unique distinguished STS triple.
The four residual differences therefore have to be all the nonzero
residues. The theorem characterizes this condition by power sums.
-/
namespace MO460505.FiveCyclicMoments

def moment (a b c d : Fin 5) (exponent : Nat) : Nat :=
  (a.val ^ exponent + b.val ^ exponent + c.val ^ exponent + d.val ^ exponent) % 5

def allNonzeroResidues (a b c d : Fin 5) : Prop :=
  [a,b,c,d].Nodup ∧ (0 : Fin 5) ∉ [a,b,c,d]

instance (a b c d : Fin 5) : Decidable (allNonzeroResidues a b c d) := by
  unfold allNonzeroResidues
  infer_instance

/- A group pair has its required five differences exactly once if and
only if these four power-sum congruences hold. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem completeDifferenceTest : ∀ a b c d : Fin 5,
    allNonzeroResidues a b c d ↔
    moment a b c d 1 = 0 ∧ moment a b c d 2 = 0 ∧
    moment a b c d 3 = 0 ∧ moment a b c d 4 = 4 := by decide

#print axioms completeDifferenceTest

end MO460505.FiveCyclicMoments
