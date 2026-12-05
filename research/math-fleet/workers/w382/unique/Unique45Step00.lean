import PackingCheck

namespace Erdos142Interval90.UniquePacking

open FourTermInterval.Packing

def reject25 : Certificate :=
  .packing [(7,9), (15,5), (16,3), (20,5), (16,9), (3,9), (1,11), (5,11), (11,9), (4,9), (37,1), (9,8)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked25 : check 45 22 reject25
    [25, 0, 4, 12, 16, 20, 22, 30, 32, 34, 38, 40, 44] [2, 6, 8, 10, 14, 18, 24, 26, 28, 36, 42] = true := by decide +kernel

end Erdos142Interval90.UniquePacking
