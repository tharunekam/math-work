module
prelude
public import CoreShell32Intervals

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.CoreShell32

theorem recurrences064_064 : Interval (recurrenceTest) 64 80 :=
  interval_of_block 64 16 (by decide +kernel)

theorem recurrences064_080 : Interval (recurrenceTest) 80 96 :=
  interval_of_block 80 16 (by decide +kernel)

theorem recurrences064_096 : Interval (recurrenceTest) 96 112 :=
  interval_of_block 96 16 (by decide +kernel)

theorem recurrences064_112 : Interval (recurrenceTest) 112 128 :=
  interval_of_block 112 16 (by decide +kernel)

theorem recurrences064 : Interval (recurrenceTest) 64 128 :=
  (interval_join (interval_join recurrences064_064 recurrences064_080) (interval_join recurrences064_096 recurrences064_112))

end A154258.CoreShell32
