import PackingCheck

namespace Erdos142Interval90.UniquePacking

open FourTermInterval.Packing

def reject39 : Certificate :=
  .packing []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked39 : check 45 22 reject39
    [17, 35, 31, 19, 15, 11, 9, 5, 3, 1, 0, 4, 12, 16, 20, 22, 30, 32, 34, 38, 40, 44] [39, 43, 41, 33, 7, 37, 29, 21, 13, 23, 27, 25, 2, 6, 8, 10, 14, 18, 24, 26, 28, 36, 42] = true := by decide +kernel

end Erdos142Interval90.UniquePacking
