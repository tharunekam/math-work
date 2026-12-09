import GlobalWeightedCriterion
import CanonicalRangeFifteen

/-! The second import is the unchanged accepted canonical R2.H1 proof,
whose registered theorem is OMA.solution. -/
namespace SierpinskiEgyptianWeighted

theorem registered_composite_through_thirty {n : ℕ} (low : 2≤n) (high : n≤10^30)
    (composite : ¬n.Prime) (free : ¬5∣n) : Weighted n := by
  apply composite_through_square (B:=1000000000000000) OMA.solution low _ composite free
  exact high

end SierpinskiEgyptianWeighted
