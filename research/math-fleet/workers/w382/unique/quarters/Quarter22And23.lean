import Quarter22Part00
import Quarter22Part01
import Quarter22Part02
import Quarter22Part03
import Quarter22Part04
import Quarter22Part05
import Quarter22Part06
import Quarter22Part07
import Quarter22Part08
import Quarter22Part09
import Quarter22Part10
import Quarter22Part11
import Quarter22Part12
import Quarter22Part13
import Quarter22Part14
import Quarter22Part15
import Quarter22Part16
import Quarter22Part17
import Quarter22Part18
import Quarter22Part19
import Quarter22Part20
import Quarter22Part21
import Quarter22Part22
import Quarter22Part23
import Quarter22Part24

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem case38 : Bound [7, 9] [6, 11] :=
  splitBound 13 (by decide) case39 case56

private theorem case22 : Bound [7, 9] [11] :=
  splitBound 6 (by decide) case23 case38

private theorem case2 : Bound [7, 9] [] :=
  splitBound 11 (by decide) case3 case22

private theorem case102 : Bound [12, 9] [8, 15, 7] :=
  splitBound 6 (by decide) case103 case118

private theorem case92 : Bound [12, 9] [15, 7] :=
  splitBound 8 (by decide) case93 case102

private theorem case78 : Bound [12, 9] [7] :=
  splitBound 15 (by decide) case79 case92

private theorem case128 : Bound [13, 9] [12, 7] :=
  splitBound 17 (by decide) case129 case138

private theorem case155 : Bound [9] [13, 12, 7] :=
  splitBound 6 (by decide) case156 case173

private theorem case127 : Bound [9] [12, 7] :=
  splitBound 13 (by decide) case128 case155

private theorem case77 : Bound [9] [7] :=
  splitBound 12 (by decide) case78 case127

private theorem case1 : Bound [9] [] :=
  splitBound 7 (by decide) case2 case77

private theorem case206 : Bound [12, 14] [8, 9] :=
  splitBound 16 (by decide) case207 case218

private theorem case194 : Bound [12, 14] [9] :=
  splitBound 8 (by decide) case195 case206

private theorem case236 : Bound [6, 14] [12, 9] :=
  splitBound 4 (by decide) case237 case248

private theorem case261 : Bound [14] [6, 12, 9] :=
  splitBound 15 (by decide) case262 case281

private theorem case235 : Bound [14] [12, 9] :=
  splitBound 6 (by decide) case236 case261

private theorem case193 : Bound [14] [9] :=
  splitBound 12 (by decide) case194 case235

private theorem case311 : Bound [4] [6, 14, 9] :=
  splitBound 7 (by decide) case312 case325

private theorem case291 : Bound [4] [14, 9] :=
  splitBound 6 (by decide) case292 case311

private theorem case345 : Bound [15] [4, 14, 9] :=
  splitBound 17 (by decide) case346 case363

private theorem case344 : Bound [] [4, 14, 9] :=
  splitBound 15 (by decide) case345 case378

private theorem case290 : Bound [] [14, 9] :=
  splitBound 4 (by decide) case291 case344

private theorem case192 : Bound [] [9] :=
  splitBound 14 (by decide) case193 case290

private theorem case0 : Bound [] [] :=
  splitBound 9 (by decide) case1 case192

theorem upper22 {s : Nat → Bool} (free : Free s 22) : count s 0 22 ≤ 13 :=
  case0 s free (by simp) (by simp)

theorem upper23 {s : Nat → Bool} (free : Free s 23) : count s 0 23 ≤ 14 := by
  let t (i : Nat) := s (i+1)
  have shifted : Free t 22 := by
    intro a d hd hi h0 h1 h2 h3
    apply free (a+1) d hd (by omega) h0
    · simpa only [t, show a+1+d = a+d+1 by omega] using h1
    · simpa only [t, show a+1+2*d = a+2*d+1 by omega] using h2
    · simpa only [t, show a+1+3*d = a+3*d+1 by omega] using h3
  have bound := upper22 shifted
  change count s 1 22 ≤ 13 at bound
  change (if s 0 then 1 else 0) + count s 1 22 ≤ 14
  split <;> omega

#print axioms upper22

#print axioms upper23

end Erdos142Interval90.UniversalQuarters
