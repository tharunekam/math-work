import PackingCheck

namespace Erdos142Interval90.UniquePacking

open FourTermInterval.Packing

def reject27 : Certificate :=
  .split 21 (.packing [(3,9), (5,11), (13,7), (12,5), (19,1), (20,1), (22,5), (12,9), (20,7), (9,6), (11,9), (30,1)]) (.packing [(5,11), (13,7), (12,5), (22,5), (20,7), (1,11), (11,9), (30,1), (3,12), (19,8)])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked27 : check 45 22 reject27
    [27, 0, 4, 12, 16, 20, 22, 30, 32, 34, 38, 40, 44] [25, 2, 6, 8, 10, 14, 18, 24, 26, 28, 36, 42] = true := by decide +kernel

end Erdos142Interval90.UniquePacking
