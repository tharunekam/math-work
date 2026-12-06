import W51ForcedSingletonLedger

namespace W51.SingletonBank01
open W51.ForcedSingletonLedger

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem checked028 : Interval 21 0 8 := by
  unfold Interval
  decide +kernel

theorem checked029 : Interval 21 8 8 := by
  unfold Interval
  decide +kernel

theorem checked030 : Interval 21 16 8 := by
  unfold Interval
  decide +kernel

theorem checked031 : Interval 21 24 8 := by
  unfold Interval
  decide +kernel

theorem checked032 : Interval 21 32 8 := by
  unfold Interval
  decide +kernel

theorem checked033 : Interval 21 40 8 := by
  unfold Interval
  decide +kernel

theorem checked034 : Interval 21 48 8 := by
  unfold Interval
  decide +kernel

theorem checked035 : Interval 21 56 8 := by
  unfold Interval
  decide +kernel

theorem checked036 : Interval 21 64 1 := by
  unfold Interval
  decide +kernel

theorem checked037 : Interval 22 0 5 := by
  unfold Interval
  decide +kernel

theorem checked038 : Interval 22 5 5 := by
  unfold Interval
  decide +kernel

theorem checked039 : Interval 22 10 5 := by
  unfold Interval
  decide +kernel

theorem checked040 : Interval 22 15 5 := by
  unfold Interval
  decide +kernel

#print axioms checked028
#print axioms checked029
#print axioms checked030
#print axioms checked031
#print axioms checked032
#print axioms checked033
#print axioms checked034
#print axioms checked035
#print axioms checked036
#print axioms checked037
#print axioms checked038
#print axioms checked039
#print axioms checked040
end W51.SingletonBank01
