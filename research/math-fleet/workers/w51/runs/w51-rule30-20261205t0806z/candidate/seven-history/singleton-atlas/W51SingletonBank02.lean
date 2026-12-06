import W51ForcedSingletonLedger

namespace W51.SingletonBank02
open W51.ForcedSingletonLedger

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem checked041 : Interval 22 20 5 := by
  unfold Interval
  decide +kernel

theorem checked042 : Interval 22 25 6 := by
  unfold Interval
  decide +kernel

theorem checked043 : Interval 22 31 6 := by
  unfold Interval
  decide +kernel

theorem checked044 : Interval 22 37 6 := by
  unfold Interval
  decide +kernel

theorem checked045 : Interval 22 43 6 := by
  unfold Interval
  decide +kernel

theorem checked046 : Interval 22 49 6 := by
  unfold Interval
  decide +kernel

theorem checked047 : Interval 22 55 5 := by
  unfold Interval
  decide +kernel

theorem checked048 : Interval 23 0 3 := by
  unfold Interval
  decide +kernel

theorem checked049 : Interval 23 3 3 := by
  unfold Interval
  decide +kernel

theorem checked050 : Interval 23 6 3 := by
  unfold Interval
  decide +kernel

theorem checked051 : Interval 23 9 3 := by
  unfold Interval
  decide +kernel

theorem checked052 : Interval 23 12 3 := by
  unfold Interval
  decide +kernel

#print axioms checked041
#print axioms checked042
#print axioms checked043
#print axioms checked044
#print axioms checked045
#print axioms checked046
#print axioms checked047
#print axioms checked048
#print axioms checked049
#print axioms checked050
#print axioms checked051
#print axioms checked052
end W51.SingletonBank02
