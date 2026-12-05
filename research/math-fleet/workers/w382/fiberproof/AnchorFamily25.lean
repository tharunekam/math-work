import Anchor31512205329045Physical
import FiberApplication

namespace Erdos142Interval90.AnchorFamily25
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CatalogueCNF Erdos142Interval90.FiberApplication

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def words : List Nat := [31529653633975,31529653635991,31529653635997,31529653666487,31529653666717,31529653666741,31787351704247,31804263105463,31804263107479,31804263107485,31804263137975,31804263138205,31804263138229,31804531540663,31804531542679,31804531542685,31804531573399,31804531573405,31804531573429,32611985392567,32611985394583,32611985394589,32611985425079,32611985425309,32611985425333]

theorem covers25 {s : Nat → Bool} (free : Free s 90) (listed : mask (part s 0) 0 45 ∈ words) :
    count s 0 90 ≤ 40 :=
  cap_family (fixed:=31512205329045) (words:=words) (by decide +kernel)
    Anchor31512205329045.Physical.upper free listed

theorem reaches17 : ∃ s : Nat → Bool, Free s 90 ∧ mask (part s 0) 0 45 = 31512205329045 ∧
    count (part s 1) 0 45 = 17 := by
  refine ⟨(1037583670794439004399256379 : Nat).testBit,lift_free (by decide +kernel),?_,?_⟩ <;> decide +kernel

#print axioms covers25
#print axioms reaches17
end Erdos142Interval90.AnchorFamily25
