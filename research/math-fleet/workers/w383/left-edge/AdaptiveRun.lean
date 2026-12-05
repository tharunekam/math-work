import SmallClockRun
import JumpClockRun

namespace Rule30AdaptiveRun
open Rule30LeftClocks Rule30PairSeparation

theorem run_le_from_clock (x : Nat → Int → Bool) (seed : Rule30WhiteGap.single x) (law : RuleLaw x)
    (a K n : Nat) (b : Bool)
    (age : 8*clock (site x) (K+2)*(K+8*clock (site x) (K+2)+8)≤a)
    (run : ∀t<n, x (a+t) 0=b) : n≤a-K := by
  let v := site x
  let k := K+2
  let P := clock v k
  let h := K+8*P+6
  have pos : 0<P := clock_pos v k
  have outer : 8*P*(h+2)≤a := age
  rcases two_crossings v k h (by dsimp [k,h]; omega) with small | large
  · exact small_clock_run x seed law a K n h P b pos rfl outer small run
  · obtain ⟨i,j,ki,ij,jh,bi,bj,cj⟩ := large
    exact jump_clock_run x seed law a K n i j h P b pos outer ki ij jh bi bj cj run

end Rule30AdaptiveRun
#print axioms Rule30AdaptiveRun.run_le_from_clock
