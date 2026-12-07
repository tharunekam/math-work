import RamseyOverlapRatio
import RamseyWeightedDiagonal

namespace Erdos77Overlap

open SimpleGraph

/-- Weighted trace arithmetic and global opposite-neighborhood incidence
yield 576/23 for the consecutive ratio once k≥2^18. -/
theorem diagonal_576_over_23 {k : ℕ} (big : 262144≤k) :
    23*diagonalRamsey (k+1) ≤ 576*diagonalRamsey k := by
  apply ratio_from_degree k 24 (by omega) (by decide)
  intro n G inst v red blue
  simpa only [SimpleGraph.card_neighborFinset_eq_degree] using
    Erdos77Traces.weighted_degree G k big v red blue

end Erdos77Overlap

#print axioms Erdos77Overlap.diagonal_576_over_23
