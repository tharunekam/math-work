prelude
import OccupiedShortGaps

namespace Rule30SingletonReturn
open Rule30SharpFlipTransfer (Orbit Law)
open Rule30SpatialGaps (box blacks pairs rectangle)
open Rule30BlackPacking (radius)
open Rule30BlackSingleton (Seed black_triangle)
open Rule30OccupiedGaps (injection_count)

/-- The canonical isolated black seed has at least 4^k black observations by time 2(3^k−1).
Both time and space limits are explicit to permit finite-window comparisons. -/
theorem population (x : Orbit) (law : Law x) (seed : Seed x) (k : Nat) :
    let R := radius k
    4^k ≤ box (blacks x 0 (2*R+1)) (-2*(R:Int)) (4*R+1) := by
  dsimp only
  obtain ⟨f,inside,inj⟩:=black_triangle x seed law k
  apply injection_count _ _ _ _ _ _ f _ inj
  intro i hi
  obtain ⟨late,west,east,hit⟩:=inside i hi
  exact ⟨Nat.zero_le _,by omega,by omega,by omega,hit⟩

/-- Actual returns in the true single black seed. Each counted return is a black
observation with an earlier black at the same site within the indicated gap. -/
theorem short_returns (x : Orbit) (law : Law x) (seed : Seed x) (k : Nat) :
    let R:=radius k
    let W:=4*R+1
    let n:=2*R+1
    let w:= -2*(R:Int)
    4^k ≤ 3*box (pairs x 8 0 n) w W + 24*R+7 ∧
    4^k ≤ 4*box (pairs x 7 0 n) w W + 24*R+7 := by
  dsimp only
  have total_:=population x law seed k
  have inequalities:=rectangle x law 0 (2*radius k+1) (4*radius k+1) (-2*(radius k:Int))
  omega

end Rule30SingletonReturn
#print axioms Rule30SingletonReturn.population
#print axioms Rule30SingletonReturn.short_returns
