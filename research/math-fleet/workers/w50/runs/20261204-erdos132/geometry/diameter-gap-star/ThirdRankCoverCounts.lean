import Std

namespace Erdos132.ThirdRankCover

/-- Counting the missing double incidence left by an omitted disk switch. -/
theorem missing_switch (ordinary n d incidences m : Nat)
    (size : n = ordinary + d + 2) (enlarged : incidences + 2 ≤ ordinary + 1 + 5)
    (remaining : m ≤ incidences + 3) : m+d ≤ n+5 := by omega

/-- Equal-disk counting at the second distance bounds the number of unused sites. -/
theorem inactive (n h c z f u incidence second : Nat)
    (population : h+z ≤ n) (internal : f ≤ h)
    (disks : incidence ≤ n-h-z+c) (edges : second + u ≤ f+incidence)
    (frequent : n < second) : z+h+u+1 ≤ c+f ∧ z+1 ≤ c := by omega

/-- Counts at two consecutive ranks, retaining the true number h of diameter endpoints. -/
theorem linear_cover (n h c z inside diameter active inactive third : Nat)
    (ordinary_internal : inside ≤ 2*c+z) (diameter_internal : diameter ≤ h)
    (supported : active ≤ 2*c) (short_disks : inactive ≤ z+c)
    (covered : third ≤ inside + diameter + active + inactive)
    (unused : z+1 ≤ c) (frequent : n < third) : n+3 ≤ 7*c+h := by omega

/-- A vertex cover of the two largest distance graphs forces a linear matching. -/
theorem joint_cover (n h c f q t : Nat) (count : n+3 ≤ 7*c+h)
    (cover : c ≤ h+q) (effective : h+1 ≤ 7*f) (size : f+q ≤ t) :
    n+11 ≤ 56*f+7*q ∧ n+11 ≤ 56*t := by omega

theorem maximal_matching (n t m : Nat) (cover : n+11 ≤ 56*t)
    (endpoints : t ≤ 2*m) : n+11 ≤ 112*m := by omega

/-- Each cycle diameter endpoint contributes itself and at most two nonpendant neighbors. -/
theorem mixed_odd_cycle (n h c k s t : Nat) (count : n+3 ≤ 7*c+h)
    (ordinary_cover : c ≤ h+t) (effective : h+1 ≤ 7*k)
    (nonpendant_cover : k ≤ 3*s) : n+11 ≤ 168*s+7*t ∧ n+11 ≤ 168*(s+t) := by omega

end Erdos132.ThirdRankCover

#print axioms Erdos132.ThirdRankCover.missing_switch
#print axioms Erdos132.ThirdRankCover.inactive
#print axioms Erdos132.ThirdRankCover.linear_cover
#print axioms Erdos132.ThirdRankCover.joint_cover
#print axioms Erdos132.ThirdRankCover.maximal_matching
#print axioms Erdos132.ThirdRankCover.mixed_odd_cycle
