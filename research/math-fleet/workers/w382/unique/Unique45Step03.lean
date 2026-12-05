import PackingCheck

namespace Erdos142Interval90.UniquePacking

open FourTermInterval.Packing

def reject13 : Certificate :=
  .split 29 (.packing [(11,9), (13,3), (29,1), (29,3), (29,5), (7,5), (3,9), (34,3), (1,4)]) (.packing [(13,3), (4,9), (7,5), (3,9), (0,11), (37,1), (32,3), (1,4)])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked13 : check 45 22 reject13
    [13, 0, 4, 12, 16, 20, 22, 30, 32, 34, 38, 40, 44] [23, 27, 25, 2, 6, 8, 10, 14, 18, 24, 26, 28, 36, 42] = true := by decide +kernel

end Erdos142Interval90.UniquePacking
