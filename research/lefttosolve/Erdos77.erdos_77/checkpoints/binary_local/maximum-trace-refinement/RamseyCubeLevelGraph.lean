import RamseyFractionalGraph
import RamseyCubeLevelCore

namespace Erdos77CubeLevel

open SimpleGraph

/-- At level three, the weighted trace width floor(2k/9) gives a
fractional one-color degree ceiling of 9/2 and mixed ratio 81/14. -/
theorem successor_at_three {k : ℕ} (big : 117≤k) (high : 3^k≤diagonalRamsey k-1) :
    14*diagonalRamsey (k+1)≤81*diagonalRamsey k := by
  apply Erdos77Fractional.successor_from_weighted_trace k 2 9 (2*k/9) 3 (by omega) (by decide)
    (by decide) (by omega)
  intro L weighted
  exact price k L _ big high weighted

theorem jump_excludes_three {k : ℕ} (big : 117≤k)
    (jump : 81*diagonalRamsey k<14*diagonalRamsey (k+1)) : diagonalRamsey k≤3^k := by
  by_contra! large
  have h := successor_at_three big (show 3^k≤diagonalRamsey k-1 by omega)
  omega

end Erdos77CubeLevel

#print axioms Erdos77CubeLevel.successor_at_three
#print axioms Erdos77CubeLevel.jump_excludes_three
