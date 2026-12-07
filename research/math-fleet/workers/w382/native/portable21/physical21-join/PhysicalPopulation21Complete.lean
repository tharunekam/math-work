import MixedBoardBridge
import PhysicalRightRoute
import SurvivorBankComplete

namespace Erdos142Interval90.PhysicalPopulation21
open FourTermInterval

theorem opposite {s : Nat → Bool} (free : Free s 90) (weight : count s 0 45 = 21) :
    count s 45 45 ≤ 19 :=
  LeftZdd.balanced_right_bound WholeRight.all_survivors_safe
    MixedFront.physical_right_coverage free weight

theorem exact_twenty_one (s : Nat → Bool) (free : Free s 90) (weight : count s 0 45 = 21) :
    count s 0 90 ≤ 40 :=
  LeftZdd.balanced_total_bound WholeRight.all_survivors_safe
    MixedFront.physical_right_coverage free weight

#print axioms opposite
#print axioms exact_twenty_one
end Erdos142Interval90.PhysicalPopulation21
