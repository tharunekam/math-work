import PackingCheck

namespace Erdos142Interval90.UniquePacking

open FourTermInterval.Packing

def reject23 : Certificate :=
  .split 29 (.packing [(1,11), (9,7), (11,9), (20,1), (29,1), (29,3), (16,7), (29,5), (7,5), (13,3)]) (.packing [(1,11), (9,7), (20,1), (16,7), (7,5), (13,3), (0,11), (32,3), (15,8)])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked23 : check 45 22 reject23
    [23, 0, 4, 12, 16, 20, 22, 30, 32, 34, 38, 40, 44] [27, 25, 2, 6, 8, 10, 14, 18, 24, 26, 28, 36, 42] = true := by decide +kernel

end Erdos142Interval90.UniquePacking
