import OnlyPopulation21
import BalancedCrossingCore

namespace Erdos142Interval90.DenseFinish
open FourTermInterval Erdos142Interval90.BalancedCrossing

private theorem shapes : RemainingShapes := fun free many => remaining_populations free many

theorem upper41_iff_balanced_crossing :
    (∀ s : Nat → Bool, Free s 90 → count s 0 90 ≤ 41) ↔ BalancedPairTest 21 21 :=
  upper41_iff_balanced_pair_test shapes

theorem upper40_iff_balanced_crossings :
    (∀ s : Nat → Bool, Free s 90 → count s 0 90 ≤ 40) ↔
      BalancedPairTest 21 20 ∧ BalancedPairTest 21 21 :=
  upper40_iff_two_pair_tests shapes

#print axioms upper41_iff_balanced_crossing
#print axioms upper40_iff_balanced_crossings
end Erdos142Interval90.DenseFinish
