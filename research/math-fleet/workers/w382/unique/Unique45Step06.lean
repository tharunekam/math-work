import PackingCheck

namespace Erdos142Interval90.UniquePacking

open FourTermInterval.Packing

def reject37 : Certificate :=
  .packing [(31,3), (37,1), (34,3), (7,5), (0,11), (32,3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked37 : check 45 22 reject37
    [37, 0, 4, 12, 16, 20, 22, 30, 32, 34, 38, 40, 44] [29, 21, 13, 23, 27, 25, 2, 6, 8, 10, 14, 18, 24, 26, 28, 36, 42] = true := by decide +kernel

end Erdos142Interval90.UniquePacking
