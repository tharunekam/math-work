import PackingCheck

namespace Erdos142Interval90.UniquePacking

open FourTermInterval.Packing

def reject29 : Certificate :=
  .split 17 (.packing [(7,5), (11,9), (29,1), (29,3), (29,5), (4,13), (5,12)]) (.packing [(11,9), (29,1), (29,3), (29,5), (34,3), (1,2)])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked29 : check 45 22 reject29
    [29, 0, 4, 12, 16, 20, 22, 30, 32, 34, 38, 40, 44] [21, 13, 23, 27, 25, 2, 6, 8, 10, 14, 18, 24, 26, 28, 36, 42] = true := by decide +kernel

end Erdos142Interval90.UniquePacking
