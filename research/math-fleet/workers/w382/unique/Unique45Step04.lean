import PackingCheck

namespace Erdos142Interval90.UniquePacking

open FourTermInterval.Packing

def reject21 : Certificate :=
  .packing [(3,9), (19,1), (12,9), (7,5), (11,9), (30,1), (32,3), (34,3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked21 : check 45 22 reject21
    [21, 0, 4, 12, 16, 20, 22, 30, 32, 34, 38, 40, 44] [13, 23, 27, 25, 2, 6, 8, 10, 14, 18, 24, 26, 28, 36, 42] = true := by decide +kernel

end Erdos142Interval90.UniquePacking
