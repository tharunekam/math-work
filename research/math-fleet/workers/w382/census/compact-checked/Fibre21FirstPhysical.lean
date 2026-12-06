import Fibre21Scores
namespace Erdos142Interval90.Fibre21.Checked
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.Fibre21
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem physical_example : continuation backScore Back.rows 16293641531523 = true := by decide +kernel
theorem bound_example {s : Nat → Bool} (free : Free s 90) (size : count s 0 45 = 21)
    (first : mask s 0 45 = 16293641531523) : count s 0 90 ≤ 40 := by
  apply continuation_sound free size back_valid Back.rows
  rw [first]
  exact physical_example
#print axioms bound_example
end Erdos142Interval90.Fibre21.Checked
