import W51ForcedSingletonLedger

namespace W51.SingletonBank03
open W51.ForcedSingletonLedger

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem checked053 : Interval 23 15 3 := by
  unfold Interval
  decide +kernel

theorem checked054 : Interval 23 18 3 := by
  unfold Interval
  decide +kernel

theorem checked055 : Interval 23 21 4 := by
  unfold Interval
  decide +kernel

theorem checked056 : Interval 23 25 4 := by
  unfold Interval
  decide +kernel

theorem checked057 : Interval 23 29 4 := by
  unfold Interval
  decide +kernel

theorem checked058 : Interval 23 33 4 := by
  unfold Interval
  decide +kernel

theorem checked059 : Interval 23 37 4 := by
  unfold Interval
  decide +kernel

theorem checked060 : Interval 23 41 4 := by
  unfold Interval
  decide +kernel

theorem checked061 : Interval 23 45 2 := by
  unfold Interval
  decide +kernel

theorem checked062 : Interval 24 0 2 := by
  unfold Interval
  decide +kernel

theorem checked063 : Interval 24 2 2 := by
  unfold Interval
  decide +kernel

theorem checked064 : Interval 24 4 2 := by
  unfold Interval
  decide +kernel

#print axioms checked053
#print axioms checked054
#print axioms checked055
#print axioms checked056
#print axioms checked057
#print axioms checked058
#print axioms checked059
#print axioms checked060
#print axioms checked061
#print axioms checked062
#print axioms checked063
#print axioms checked064
end W51.SingletonBank03
