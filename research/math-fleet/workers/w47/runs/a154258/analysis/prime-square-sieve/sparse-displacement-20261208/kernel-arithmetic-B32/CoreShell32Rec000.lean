module
prelude
public import CoreShell32Intervals

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.CoreShell32

theorem recurrences000_000 : Interval (recurrenceTest) 0 16 :=
  interval_of_block 0 16 (by decide +kernel)

theorem recurrences000_016 : Interval (recurrenceTest) 16 32 :=
  interval_of_block 16 16 (by decide +kernel)

theorem recurrences000_032 : Interval (recurrenceTest) 32 48 :=
  interval_of_block 32 16 (by decide +kernel)

theorem recurrences000_048 : Interval (recurrenceTest) 48 64 :=
  interval_of_block 48 16 (by decide +kernel)

theorem recurrences000 : Interval (recurrenceTest) 0 64 :=
  (interval_join (interval_join recurrences000_000 recurrences000_016) (interval_join recurrences000_032 recurrences000_048))

end A154258.CoreShell32
