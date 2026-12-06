import W51ForcedSingletonLedger

namespace W51.SingletonBank00
open W51.ForcedSingletonLedger

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem checked000 : Interval 1 0 3 := by
  unfold Interval
  decide +kernel

theorem checked001 : Interval 2 0 3 := by
  unfold Interval
  decide +kernel

theorem checked002 : Interval 3 0 7 := by
  unfold Interval
  decide +kernel

theorem checked003 : Interval 4 0 9 := by
  unfold Interval
  decide +kernel

theorem checked004 : Interval 5 0 10 := by
  unfold Interval
  decide +kernel

theorem checked005 : Interval 6 0 12 := by
  unfold Interval
  decide +kernel

theorem checked006 : Interval 7 0 21 := by
  unfold Interval
  decide +kernel

theorem checked007 : Interval 8 0 17 := by
  unfold Interval
  decide +kernel

theorem checked008 : Interval 9 0 20 := by
  unfold Interval
  decide +kernel

theorem checked009 : Interval 10 0 23 := by
  unfold Interval
  decide +kernel

theorem checked010 : Interval 11 0 34 := by
  unfold Interval
  decide +kernel

theorem checked011 : Interval 12 0 25 := by
  unfold Interval
  decide +kernel

theorem checked012 : Interval 13 0 39 := by
  unfold Interval
  decide +kernel

theorem checked013 : Interval 14 0 29 := by
  unfold Interval
  decide +kernel

theorem checked014 : Interval 15 0 31 := by
  unfold Interval
  decide +kernel

theorem checked015 : Interval 16 0 48 := by
  unfold Interval
  decide +kernel

theorem checked016 : Interval 17 0 42 := by
  unfold Interval
  decide +kernel

theorem checked017 : Interval 17 42 9 := by
  unfold Interval
  decide +kernel

theorem checked018 : Interval 18 0 28 := by
  unfold Interval
  decide +kernel

theorem checked019 : Interval 18 28 9 := by
  unfold Interval
  decide +kernel

theorem checked020 : Interval 19 0 18 := by
  unfold Interval
  decide +kernel

theorem checked021 : Interval 19 18 19 := by
  unfold Interval
  decide +kernel

theorem checked022 : Interval 19 37 1 := by
  unfold Interval
  decide +kernel

theorem checked023 : Interval 20 0 12 := by
  unfold Interval
  decide +kernel

theorem checked024 : Interval 20 12 12 := by
  unfold Interval
  decide +kernel

theorem checked025 : Interval 20 24 13 := by
  unfold Interval
  decide +kernel

theorem checked026 : Interval 20 37 13 := by
  unfold Interval
  decide +kernel

theorem checked027 : Interval 20 50 3 := by
  unfold Interval
  decide +kernel

#print axioms checked000
#print axioms checked001
#print axioms checked002
#print axioms checked003
#print axioms checked004
#print axioms checked005
#print axioms checked006
#print axioms checked007
#print axioms checked008
#print axioms checked009
#print axioms checked010
#print axioms checked011
#print axioms checked012
#print axioms checked013
#print axioms checked014
#print axioms checked015
#print axioms checked016
#print axioms checked017
#print axioms checked018
#print axioms checked019
#print axioms checked020
#print axioms checked021
#print axioms checked022
#print axioms checked023
#print axioms checked024
#print axioms checked025
#print axioms checked026
#print axioms checked027
end W51.SingletonBank00
