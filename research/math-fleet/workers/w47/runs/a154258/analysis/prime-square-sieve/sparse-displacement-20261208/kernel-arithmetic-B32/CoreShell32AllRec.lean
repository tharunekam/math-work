module
prelude
public import CoreShell32Rec000
public import CoreShell32Rec064
public import CoreShell32Rec128
public import CoreShell32Rec192
public import CoreShell32Rec256
public import CoreShell32Rec320
public import CoreShell32Rec384
public import CoreShell32Rec448
public import CoreShell32Rec512
public import CoreShell32Rec576
public import CoreShell32Rec640

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.CoreShell32

theorem allRecurrences : Interval recurrenceTest 0 700 :=
  (interval_join (interval_join (interval_join recurrences000 recurrences064) (interval_join recurrences128 (interval_join recurrences192 recurrences256))) (interval_join (interval_join recurrences320 (interval_join recurrences384 recurrences448)) (interval_join recurrences512 (interval_join recurrences576 recurrences640))))

#print axioms allRecurrences

end A154258.CoreShell32
